import Proofs.WittVector.WittNumberFieldPlace21
import Proofs.General.AuxLeLemmas159
import Proofs.NumberField.NumberFieldMvpolyFinrankEq19
import Proofs.WittVector.WittNumberFieldPlaceMem

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243
  aux_sym_5167.V.aux_sym_309
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)

namespace AuxNs1132

theorem aux_le_lem_1894 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ}
    (h : k ≤ k') :
    submoduleDef_45 p (fun _ : ν => n) K 1 (k : ℝ) ≤ submoduleDef_45 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  aux_sym_6919.2 fun b hb => (aux_sym_6919.1 hQ b hb).trans (Nat.cast_le.2 h)

theorem aux_le_lem_3350 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (h : k ≤ k') : aux_sym_8787 p K n k r ≤ aux_sym_8787 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (aux_le_lem_1894 h))

theorem of_witt_mvpoly_lem_23 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : AuxNs2862 p K n den num e u τ γ a a' κ E k)
    (hk : k ≤ k') :
    AuxNs2862 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_step_8519, h_step_34179, hH⟩ := h
  refine ⟨𝒳, h1.trans (aux_le_lem_1894 hk), h2, fun Q hQ => ?_, H, h_step_8519, h_step_34179,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (aux_le_lem_3350 _ hk) _) (aux_le_lem_1894 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, aux_le_lem_1894 hk hB, SetLike.le_def.1
      (mul_le_mul' (aux_le_lem_3350 _ hk) (aux_le_lem_1894 hk)) hB'⟩

theorem aux_sym_6714 {g g' : ℕ} {ν : Type} {P : MvPolynomial ν ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end AuxNs1132

end aux_sym_5167.V.aux_sym_7037.AuxNs207

end

end

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243
  aux_sym_5167.V.aux_sym_309 Height
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)

namespace AuxNs3555

def auxDef_3738 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem aux_lem_11972 {γ ι ζ φ : Type} {𝒜 : aux_sym_280 γ ι ζ φ} {g g' : ℕ} (h : AuxNs3237 g 𝒜)
    (hg : g ≤ g') :
    AuxNs3237 g' 𝒜 :=
  ⟨aux_sym_6714 h.1 hg, ⟨h.2.1.1.trans hg, fun k => aux_sym_6714 (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => aux_sym_6714 ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => aux_sym_6714 ((h.2.2.2 f).2 k) hg⟩⟩

section Height
variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_674 (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, AuxNs5739.aux_sym_7452, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := AuxNs5739.aux_sym_8418 (x ^ i) x
    push_cast
    linarith

theorem log_finset_le_lem_50 (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, AuxNs5739.aux_sym_2091, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := AuxNs5739.aux_le_lem_992 (∑ i ∈ Finset.range m, y i) (y m)
    linarith

theorem le_of_mvpoly_lem_12 {G : ℕ → ℕ} (hQ : numberFieldSumDef_3 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : aux_sym_388 g P) (c : γ → F) (t : ι → F) {L : ℝ}
    (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (aux_sym_636 c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : AuxNs6360 g (Sum.elim c t) (aux_sym_636 c t P) := by
    refine ⟨P, 1, hP, ⟨by simp, ?_⟩, by simp, ?_⟩
    · rw [support_one, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul]
      rfl
  have h := hQ g F (γ ⊕ ι) (Sum.elim c t) _ hq
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i, ht (c i) ≤ card γ * L := by
    calc ∑ i, ht (c i) ≤ ∑ _i : γ, L := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ l, ht (t l) ≤ card ι * L := by
    calc ∑ l, ht (t l) ≤ ∑ _l : ι, L := Finset.sum_le_sum fun l _ => ht' l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_41509 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (aux_sym_636 c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h_step_41509

theorem le_of_mvpoly_poly_lem_12 {G : ℕ → ℕ} (hQ : numberFieldSumDef_3 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : AuxNs4315 g P) (c : γ → F) (t : ι → F)
    (ϑ : F) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, ht (c i) ≤ L) (ht' : ∀ l, ht (t l) ≤ L) (aux_sym_4395 : ht ϑ ≤ L) :
    ht (mvpolyPolyEvalDef_14 c t ϑ P) ≤ (g + 1) * (1 + G g * (1 + (card γ + card ι) * L) + g * L) := by
  have aux_sym_5417 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_step_41509 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  set B : ℝ := 1 + G g * (1 + (card γ + card ι) * L) + g * L with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold mvpolyPolyEvalDef_14
  rw [Polynomial.eval₂_eq_sum_range]
  have h_step_12338 : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (aux_sym_636 c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := AuxNs5739.aux_sym_8418 (aux_sym_636 c t (P.coeff i)) (ϑ ^ i)
    have h2 := aux_le_lem_674 ϑ i
    have h3 := le_of_mvpoly_lem_12 hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold aux_sym_4157.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have aux_sym_8921 : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), aux_sym_636 c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (aux_sym_636 c t (P.coeff i) * ϑ ^ i)) :=
        log_finset_le_lem_50 _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum h_step_12338
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right aux_sym_8921 hB0

theorem le_of_mvpoly_poly_lem_5 {G : ℕ → ℕ} (hQ : numberFieldSumDef_3 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : AuxNs4315 g P)
    (hD : aux_sym_388 g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (aux_sym_5952 : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J)
    (aux_sym_4395 : ht ϑ ≤ (g + 1) * J) :
    ht (mvpolyPolyEvalDef_14 c t ϑ P / aux_sym_636 c t D) ≤ auxDef_3738 G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_step_41509 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := le_of_mvpoly_poly_lem_12 hQ hP c t ϑ hL hc ht' aux_sym_4395
  have h2 := le_of_mvpoly_lem_12 hQ hD c t hc ht'
  have h3 := AuxNs5739.aux_le_lem_9477 (mvpolyPolyEvalDef_14 c t ϑ P) (aux_sym_636 c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) :=
        mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 h_step_41509
    linarith
  have aux_sym_10106 : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left aux_sym_10106 (by positivity : (0 : ℝ) ≤ g + 1)
  unfold auxDef_3738
  push_cast
  nlinarith

end Height

end AuxNs3555

end aux_sym_5167.V.aux_sym_7037.AuxNs207

end
