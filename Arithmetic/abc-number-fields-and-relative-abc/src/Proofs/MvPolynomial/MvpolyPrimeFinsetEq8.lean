import Proofs.MvPolynomial.Mvpoly43
import Proofs.WittVector.WittMvpolyAlgHom5

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349

namespace MvpolyPrimeNs

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem sum_eq_lem_382 (ω : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * aux_sym_3308 p v) := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end gen

section aux_mem_lem_2132
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem aux_mem_lem_2132 {Q : AuxStruct4 K (auxDef_994 r m)} (ω : AuxStruct24 r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ submoduleDef_45 p (auxDef_994 r m) K (aux_sym_5845 {AuxStruct24.aux_decl_275}) A)
    (h2 : Q ∈ submoduleDef_45 p (auxDef_994 r m) K (aux_sym_5845 {AuxStruct24.aux_sym_3389}) A)
    (h3 : Q ∈ submoduleDef_45 p (auxDef_994 r m) K (aux_sym_5845 {AuxStruct24.aux_decl_274}) B)
    (h4 : Q ∈ submoduleDef_45 p (auxDef_994 r m) K (aux_sym_5845 {AuxStruct24.aux_sym_246}) B)
    (h5 : Q ∈ submoduleDef_45 p (auxDef_994 r m) K (aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ)) 0) :
    Q ∈ submoduleDef_45 p (auxDef_994 r m) K ω (ω AuxStruct24.aux_decl_275 * A + ω AuxStruct24.aux_sym_3389 * A + ω AuxStruct24.aux_decl_274 * B + ω AuxStruct24.aux_sym_246 * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω AuxStruct24.aux_decl_275 * aux_sym_5845 {AuxStruct24.aux_decl_275} x + ω AuxStruct24.aux_sym_3389 * aux_sym_5845 {AuxStruct24.aux_sym_3389} x + ω AuxStruct24.aux_decl_274 * aux_sym_5845
      {AuxStruct24.aux_decl_274} x +
      ω AuxStruct24.aux_sym_246 * aux_sym_5845 {AuxStruct24.aux_sym_246} x + (∑ y, ω y) * aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω AuxStruct24.aux_decl_275) (AuxNs2270.aux_le_lem_303 {AuxStruct24.aux_decl_275} x)
    have aux_sym_6544 := mul_nonneg (hω AuxStruct24.aux_sym_3389) (AuxNs2270.aux_le_lem_303 {AuxStruct24.aux_sym_3389} x)
    have aux_sym_1186 := mul_nonneg (hω AuxStruct24.aux_decl_274) (AuxNs2270.aux_le_lem_303 {AuxStruct24.aux_decl_274} x)
    have aux_sym_9071 := mul_nonneg (hω AuxStruct24.aux_sym_246) (AuxNs2270.aux_le_lem_303 {AuxStruct24.aux_sym_246} x)
    have aux_sym_9878 := mul_nonneg hS (AuxNs2270.aux_le_lem_303 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ) x)
    by_cases hx : x ∈ ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246} : Finset (AuxStruct24 r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : aux_sym_5845 {AuxStruct24.aux_decl_275} (AuxStruct24.aux_decl_275 : AuxStruct24 r) = 1 := by simp [aux_sym_5845]
        rw [this] at n1 ⊢; linarith
      · have : aux_sym_5845 {AuxStruct24.aux_sym_3389} (AuxStruct24.aux_sym_3389 : AuxStruct24 r) = 1 := by simp [aux_sym_5845]
        rw [this] at aux_sym_6544 ⊢; linarith
      · have : aux_sym_5845 {AuxStruct24.aux_decl_274} (AuxStruct24.aux_decl_274 : AuxStruct24 r) = 1 := by simp [aux_sym_5845]
        rw [this] at aux_sym_1186 ⊢; linarith
      · have : aux_sym_5845 {AuxStruct24.aux_sym_246} (AuxStruct24.aux_sym_246 : AuxStruct24 r) = 1 := by simp [aux_sym_5845]
        rw [this] at aux_sym_9071 ⊢; linarith
    · have : aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ) x = 1 := by
        show (if x ∈ ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ : Finset (AuxStruct24 r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at aux_sym_9878 ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine aux_sym_6919.2 fun a ha => ?_
  have e : aux_sym_377 p (fun x => ω AuxStruct24.aux_decl_275 * aux_sym_5845 {AuxStruct24.aux_decl_275} x + ω AuxStruct24.aux_sym_3389 * aux_sym_5845 {AuxStruct24.aux_sym_3389} x + ω AuxStruct24.aux_decl_274 * aux_sym_5845
      {AuxStruct24.aux_decl_274} x +
      ω AuxStruct24.aux_sym_246 * aux_sym_5845 {AuxStruct24.aux_sym_246} x + (∑ y, ω y) * aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ) x) a =
      ω AuxStruct24.aux_decl_275 * aux_sym_377 p (aux_sym_5845 {AuxStruct24.aux_decl_275}) a + ω AuxStruct24.aux_sym_3389 * aux_sym_377 p (aux_sym_5845 {AuxStruct24.aux_sym_3389}) a + ω AuxStruct24.aux_decl_274 * aux_sym_377 p
          (aux_sym_5845 {AuxStruct24.aux_decl_274}) a +
      ω AuxStruct24.aux_sym_246 * aux_sym_377 p (aux_sym_5845 {AuxStruct24.aux_sym_246}) a + (∑ y, ω y) * aux_sym_377 p
          (aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ)) a := by
    simp only [sum_eq_lem_382, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have aux_sym_5336 := mul_le_mul_of_nonneg_left (aux_sym_6919.1 h1 a ha) (hω AuxStruct24.aux_decl_275)
  have aux_sym_5555 := mul_le_mul_of_nonneg_left (aux_sym_6919.1 h2 a ha) (hω AuxStruct24.aux_sym_3389)
  have aux_sym_3657 := mul_le_mul_of_nonneg_left (aux_sym_6919.1 h3 a ha) (hω AuxStruct24.aux_decl_274)
  have aux_sym_9236 := mul_le_mul_of_nonneg_left (aux_sym_6919.1 h4 a ha) (hω AuxStruct24.aux_sym_246)
  have aux_sym_4183 := mul_le_mul_of_nonneg_left (aux_sym_6919.1 h5 a ha) hS
  have := aux_lem_31732 (p := p) hle a
  rw [e] at this
  linarith

end aux_mem_lem_2132

end MvpolyPrimeNs

end aux_sym_5167.A
