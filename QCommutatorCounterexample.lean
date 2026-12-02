import Mathlib

/-!
# The q-deformed Böttcher–Wenzel inequality fails for traceless matrices

Chruściński, Kimura, Ohno and Singal (Linear Algebra Appl. 646 (2022) 95–106, arXiv:2202.11520)
conjectured that for every `q > 0` and all complex `n × n` matrices `A`, `B` with `tr A = 0` or
`tr B = 0`,

  `‖A B - q B A‖_F ^ 2 ≤ (1 + q ^ 2) ‖A‖_F ^ 2 ‖B‖_F ^ 2`.

This file proves:

* `excess_identity`: an exact formula for the difference of the two sides on an explicit family of
  real `3 × 3` matrices with `tr A = 0`;
* `conjecture_fails`: for every `q > 0`, `q ≠ 1`, the inequality fails for some complex `3 × 3`
  matrices `A`, `B` with `tr A = 0`;
* `not_conjecture`: the negation of the conjecture as a statement over all sizes;
* `both_traceless_fails_at_two`: for `q = 2` the inequality also fails for a pair of `5 × 5`
  matrices that are both traceless.
-/

namespace QBW

open Matrix

/-- Squared Frobenius norm of a complex square matrix. -/
noncomputable def frobSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2

/-- The `q`-deformed commutator `A B - q B A` of complex matrices. -/
def qComm {n : ℕ} (q : ℝ) (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  A * B - (q : ℂ) • (B * A)

/-- Squared Frobenius norm of a real square matrix. -/
def frobSqR {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2

/-- The `q`-deformed commutator of real matrices. -/
def qCommR {n : ℕ} (q : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * B - q • (B * A)

/-- A real matrix viewed as a complex matrix. -/
def toC {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  M.map Complex.ofRealHom

lemma frobSq_toC {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : frobSq (toC M) = frobSqR M := by
  simp [frobSq, frobSqR, toC, Complex.norm_real, sq_abs]

lemma qComm_toC {n : ℕ} (q : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    qComm q (toC A) (toC B) = toC (qCommR q A B) := by
  ext i j
  simp [qComm, qCommR, toC, Matrix.mul_apply]

lemma trace_toC {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (toC M).trace = ((M.trace : ℝ) : ℂ) := by
  simp [toC, Matrix.trace]

/-- The traceless matrix `A(s)`. -/
def A3 (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, s, 0; 0, -1, 0; 0, 0, 1]

/-- The matrix `B(q, b)`. -/
def B3 (q b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-q, 0, 0; b, 1, 0; 0, 0, 0]

lemma trace_A3 (s : ℝ) : (A3 s).trace = 0 := by
  simp [A3, Matrix.trace, Fin.sum_univ_three]

/-- Exact value of `‖A B - q B A‖² - (1 + q²) ‖A‖² ‖B‖²` on the family. -/
theorem excess_identity (q s b : ℝ) :
    frobSqR (qCommR q (A3 s) (B3 q b)) - (1 + q ^ 2) * frobSqR (A3 s) * frobSqR (B3 q b)
      = 2 * q * (1 - q) * b * s - (1 + 2 * q ^ 2) * b ^ 2
        - (2 * (1 + q ^ 2) ^ 2 - (1 - q) ^ 2) := by
  simp [frobSqR, qCommR, A3, B3, Fin.sum_univ_three]
  ring

/-- For every `q > 0`, `q ≠ 1`, the conjectured inequality fails for real `3 × 3` matrices with
`tr A = 0`. -/
theorem counterexample_real (q : ℝ) (hq : 0 < q) (hq1 : q ≠ 1) :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A.trace = 0 ∧
      (1 + q ^ 2) * frobSqR A * frobSqR B < frobSqR (qCommR q A B) := by
  rcases lt_or_gt_of_ne hq1 with h | h
  · have hpos : 0 < 2 * q * (1 - q) := by
      have : 0 < 1 - q := by linarith
      positivity
    refine ⟨A3 ((2 * q ^ 4 + 5 * q ^ 2 + 2 * q + 2) / (2 * q * (1 - q)) + 1), B3 q 1,
      trace_A3 _, ?_⟩
    have key := excess_identity q ((2 * q ^ 4 + 5 * q ^ 2 + 2 * q + 2) / (2 * q * (1 - q)) + 1) 1
    have hs : 2 * q * (1 - q) * 1 *
        ((2 * q ^ 4 + 5 * q ^ 2 + 2 * q + 2) / (2 * q * (1 - q)) + 1)
          = (2 * q ^ 4 + 5 * q ^ 2 + 2 * q + 2) + 2 * q * (1 - q) := by
      field_simp
    rw [hs] at key
    nlinarith [key, hpos]
  · have hpos : 0 < 2 * q * (q - 1) := by
      have : 0 < q - 1 := by linarith
      positivity
    refine ⟨A3 ((2 * q ^ 4 + 5 * q ^ 2 + 2 * q + 2) / (2 * q * (q - 1)) + 1), B3 q (-1),
      trace_A3 _, ?_⟩
    have key := excess_identity q ((2 * q ^ 4 + 5 * q ^ 2 + 2 * q + 2) / (2 * q * (q - 1)) + 1) (-1)
    have hs : 2 * q * (1 - q) * (-1) *
        ((2 * q ^ 4 + 5 * q ^ 2 + 2 * q + 2) / (2 * q * (q - 1)) + 1)
          = (2 * q ^ 4 + 5 * q ^ 2 + 2 * q + 2) + 2 * q * (q - 1) := by
      have hne : q - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hs] at key
    nlinarith [key, hpos]

/-- **The conjecture fails for every `q > 0`, `q ≠ 1`**, already for `3 × 3` complex matrices with
`tr A = 0`. -/
theorem conjecture_fails (q : ℝ) (hq : 0 < q) (hq1 : q ≠ 1) :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, (A.trace = 0 ∨ B.trace = 0) ∧
      (1 + q ^ 2) * frobSq A * frobSq B < frobSq (qComm q A B) := by
  obtain ⟨A, B, hA, h⟩ := counterexample_real q hq hq1
  refine ⟨toC A, toC B, Or.inl ?_, ?_⟩
  · rw [trace_toC, hA]
    simp
  · rw [qComm_toC, frobSq_toC, frobSq_toC, frobSq_toC]
    exact h

/-- The negation of the conjecture of Chruściński, Kimura, Ohno and Singal. -/
theorem not_conjecture :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (q : ℝ), 0 < q → ∀ (A B : Matrix (Fin n) (Fin n) ℂ),
        (A.trace = 0 ∨ B.trace = 0) →
          frobSq (qComm q A B) ≤ (1 + q ^ 2) * frobSq A * frobSq B) := by
  intro h
  obtain ⟨A, B, ht, hlt⟩ := conjecture_fails 2 (by norm_num) (by norm_num)
  exact absurd (h 3 (by norm_num) 2 (by norm_num) A B ht) (not_le.mpr hlt)

/-- A `5 × 5` matrix with trace zero. -/
def A5 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![6, 42, 0, 0, 0; 0, -3, 0, 0, 0; 0, 0, -1, 0, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, -1]

/-- A second `5 × 5` matrix with trace zero. -/
def B5 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![6, 0, 0, 0, 0; -42, -3, 0, 0, 0; 0, 0, -1, 0, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, -1]

/-- For `q = 2` the inequality fails even when both matrices are traceless, in dimension `5`. -/
theorem both_traceless_fails_at_two :
    A5.trace = 0 ∧ B5.trace = 0 ∧
      (1 + (2 : ℝ) ^ 2) * frobSqR A5 * frobSqR B5 < frobSqR (qCommR 2 A5 B5) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [A5, Matrix.trace, Fin.sum_univ_five]
    norm_num
  · simp [B5, Matrix.trace, Fin.sum_univ_five]
    norm_num
  · simp [frobSqR, qCommR, A5, B5, Fin.sum_univ_five]
    norm_num

end QBW

#print axioms QBW.excess_identity
#print axioms QBW.conjecture_fails
#print axioms QBW.not_conjecture
#print axioms QBW.both_traceless_fails_at_two
