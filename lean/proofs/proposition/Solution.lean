import Target
import Mathlib.Tactic.Ring

private theorem Six.rankImage (S T : ℕ → Prop) (f : ℕ → ℕ) (hf : StrictMono f)
    (hImage : ∀ y, T y ↔ ∃ x, S x ∧ f x = y) (n : ℕ) :
    sixRank S n = sixRank T (f n) := by
  classical
  unfold sixRank
  refine Finset.card_bij (fun x _ ↦ f x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hx ⊢
    exact ⟨hf.monotone hx.1, (hImage _).2 ⟨x, hx.2, rfl⟩⟩
  · intro x _ y _ h
    exact hf.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hy
    obtain ⟨x, hx, rfl⟩ := (hImage y).1 hy.2
    refine ⟨x, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨hf.le_iff_le.1 hy.1, hx⟩

private theorem Six.memImage (S T : ℕ → Prop) (f : ℕ → ℕ) (hf : StrictMono f)
    (hImage : ∀ y, T y ↔ ∃ x, S x ∧ f x = y) (n : ℕ) :
    S n ↔ T (f n) := by
  constructor
  · intro hn
    exact (hImage _).2 ⟨n, hn, rfl⟩
  · intro hn
    obtain ⟨x, hx, heq⟩ := (hImage _).1 hn
    rwa [hf.injective heq] at hx

private theorem Six.squareImage (n : ℕ) :
    sixSquare n ↔ ∃ k, sixRoot k ∧ k ^ 2 = n := by
  constructor
  · rintro ⟨⟨k, rfl⟩, p, hp, hnext, hsum⟩
    exact ⟨k, ⟨p, hp, hnext, hsum⟩, rfl⟩
  · rintro ⟨k, ⟨p, hp, hnext, hsum⟩, rfl⟩
    exact ⟨⟨k, rfl⟩, p, hp, hnext, hsum⟩

private theorem Six.lowerImage (n : ℕ) :
    sixSquare n ↔ ∃ p, sixLower p ∧ 2 * p + 6 = n := by
  constructor
  · rintro ⟨⟨k, hk⟩, p, hp, hnext, hsum⟩
    exact ⟨p, ⟨hp, hnext, k, hk.symm.trans hsum⟩, by omega⟩
  · rintro ⟨p, ⟨hp, hnext, k, hk⟩, rfl⟩
    exact ⟨⟨k, by omega⟩, p, hp, hnext, by omega⟩

private theorem Six.parameter (k p : ℕ) (hsum : k ^ 2 = p + (p + 6)) :
    ∃ m : ℕ, k = 2 * m ∧ p + 3 = 2 * m ^ 2 := by
  have hmod : k ^ 2 % 2 = 0 := by omega
  rw [Nat.pow_mod] at hmod
  have hrem : k % 2 = 0 := by
    by_contra h
    have hodd : k % 2 = 1 := by omega
    rw [hodd] at hmod
    exact (by decide : ¬ (1 ^ 2 % 2 = (0 : ℕ))) hmod
  have hk : k = 2 * (k / 2) := by omega
  have hsquare : (2 * (k / 2)) ^ 2 = 4 * (k / 2) ^ 2 := by ring
  use k / 2
  refine ⟨hk, ?_⟩
  rw [hk, hsquare] at hsum
  omega

theorem wishpool_solution : wishpool_target_prop := by
  have hSq : StrictMono (fun k : ℕ ↦ k ^ 2) :=
    fun _ _ h ↦ Nat.pow_lt_pow_left h (by decide)
  have hLower : StrictMono (fun p : ℕ ↦ 2 * p + 6) := by
    intro p q h
    change 2 * p + 6 < 2 * q + 6
    omega
  exact ⟨fun k p _ _ hs ↦ Six.parameter k p hs,
    Six.memImage sixRoot sixSquare _ hSq Six.squareImage,
    fun k _ ↦ Six.rankImage sixRoot sixSquare _ hSq Six.squareImage k,
    Six.memImage sixLower sixSquare _ hLower Six.lowerImage,
    fun p _ ↦ Six.rankImage sixLower sixSquare _ hLower Six.lowerImage p⟩
