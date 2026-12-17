module
public import Proofs.NumberField.NumberFieldMvpolyPolyDefs
public import Proofs.NumberField.NumberFieldDerivationMvpolyEq3
public import Proofs.NumberField.NumberFieldMvpolyAlgHom6
public import Proofs.NumberField.NumberFieldDerivationMvpoly3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst intermediateFieldMvpolyAlgHomDef)
open Fintype (card)
open NumberFieldDerivationNs2 AuxNs4013
open aux_sym_5167.V.AuxNs1934.AuxNs47 (AuxNs1589.aux_sym_6339)

namespace NumberFieldMvpolyNs15

theorem aux_le_lem_4667 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold aux_sym_6031
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

theorem aux_le_lem_7134 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (g : ℕ) :
    G (G (G (G g))) * (1 + G g * G g) ≤ G' g ∧ G (G (G g)) ≤ G' g ∧ G g ≤ G' g := by
  have hsq := aux_le_lem_4667 h.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have hmono := h.1.1
  have h_step_256 := h.2 g
  have aux_sym_7635 : G g ≤ G (G g) := hle _
  have aux_sym_4725 : G (G g) ≤ G (G (G g)) := hle _
  have aux_sym_6145 : G (G (G g)) ≤ G (G (G (G g))) := hle _
  have aux_sym_5959 : G (G (G (G g))) * (1 + G g * G g) ≤ G (G (G (G (G g)))) := by
    refine le_trans ?_ (hsq _)
    have : 1 + G g * G g ≤ G (G (G (G g))) + 2 := by nlinarith [hsq (G g)]
    nlinarith
  have chain : ∀ n, G (G (G (G (G g)))) ≤ G^[n + 5] g := by
    intro n
    induction n with
    | zero => simp [Function.iterate_succ_apply']
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, Function.iterate_succ_apply']
      exact ih.trans (hle _)
  have h4 := chain 4
  refine ⟨le_trans aux_sym_5959 (h4.trans h_step_256), le_trans (aux_sym_6145.trans (le_trans ?_ aux_sym_5959)) (h4.trans h_step_256),
    le_trans aux_sym_7635 (le_trans aux_sym_4725 (le_trans ?_ aux_sym_5959) |>.trans (h4.trans h_step_256))⟩
  · nlinarith
  · nlinarith

theorem of_mvpoly_poly_lem_7 {γ : Type} {n n' : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : AuxNs4315 n P) (hn : n ≤ n') :
    AuxNs4315 n' P :=
  ⟨h.1.trans hn, fun k => AuxNs3435.aux_sym_6714 hn (h.2 k)⟩

theorem poly_of_mvpoly_lem {γ : Type} {n : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : AuxNs4315 n P) :
    AuxNs4315 (2 * n) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ n
  · have hC : aux_sym_388 n (MvPolynomial.C ((k : ℤ) + 1) : MvPolynomial γ ℤ) :=
      AuxNs3435.mvpoly_lem_66 (by
        have : k + 1 < 2 ^ n := Nat.lt_two_pow_self.trans_le' hk |>.trans_le le_rfl
        omega)
    have := AuxNs3435.aux_lem_8754 (h.2 (k + 1)) hC
    rw [two_mul]
    convert this using 1
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h.1; omega), zero_mul]
    exact AuxNs3435.mvpoly_lem_83 _

theorem aux_ne_zero_lem_14 {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_step_16576 : W.Monic) (h_step_30850 : mvpolyPolyEvalDef_14 c T ϑ W = 0)
    (aux_sym_2099 : aux_sym_5167.V.AuxNs6735.mvpolyPolyCoeffDef c T ϑ W) : mvpolyPolyEvalDef_14 c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have aux_sym_6200 : W = 1 := h_step_16576.natDegree_eq_zero.1 (by omega)
    subst aux_sym_6200
    simp [mvpolyPolyEvalDef_14] at h_step_30850
  have := aux_sym_2099 _ (Polynomial.degree_derivative_lt h_step_16576.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, h_step_16576.coeff_natDegree, one_mul] at this
  simp only [aux_sym_636, map_add, map_natCast, map_one] at this
  norm_cast at this

theorem of_mvpoly_lem_107 {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {Q : MvPolynomial σ ℤ}
    (h : aux_sym_388 g (rename f Q)) : aux_sym_388 g Q :=
  AuxNs3435.of_mvpoly_coeff_lem_2 (Finsupp.mapDomain f) (Finsupp.mapDomain_injective hf)
    (fun b => (coeff_rename_mapDomain f hf Q b).symm) (fun b => by rw [Finsupp.degree_mapDomain]) h

theorem mvpoly_aeval_eq_of_poly_lem_7 {γ ι S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : IsUnit (mvpolyPolyEvalDef_14 c t θ B)) :
    mvpolyPolyEvalDef_14 c t θ (aux_decl_544 B A f) = mvpolyPolyEvalDef_14 c t θ B ^ f.totalDegree *
      aeval (fun l => mvpolyPolyEvalDef_14 c t θ (A l) * Ring.inverse (mvpolyPolyEvalDef_14 c t θ B)) f := by
  set b := mvpolyPolyEvalDef_14 c t θ B
  have hbv : b * Ring.inverse b = 1 := Ring.mul_inverse_cancel _ hB
  simp only [aux_decl_544, mvpolyPolyEvalDef_14, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [aux_sym_636, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  have aux_sym_8921 : ∑ i ∈ α.support, α i = α.degree := rfl
  rw [aux_sym_8921]
  have key : b ^ f.totalDegree * Ring.inverse b ^ α.degree = b ^ (f.totalDegree - α.degree) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow, hbv, one_pow, mul_one]
  change _ * b ^ (f.totalDegree - α.degree) = _
  rw [← key]
  ring

theorem aux_lem_11795 (aux_sym_5952 : finsetDef_142) (hS : AuxNs1196) (hP : mvpolyAlgHomCardDef) : AuxNs6676 := by
  intro h_step_18731 a G G' aux_sym_5024 h_step_26224 h_step_11403 h_step_17875 hInv σ _ _ r 𝓛 g x V A ρ ha hρ hsize h_step_31185 t
  let z₀ : aux_sym_5167.V.AuxStruct13 ℚ ℚ := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
  have aux_sym_1515 : z₀.val ∘ 𝓛.c = 𝓛.c := funext fun k => by simp [aux_sym_5167.V.AuxStruct13.val, z₀]
  have het := aux_sym_5952 σ r 𝓛 x V A h_step_31185
  obtain ⟨K', _, _, x', z', -, hF, hx', aux_sym_6647, hind, -⟩ := h_step_18731 ℚ ℚ 𝓛.γ (σ ⊕ Fin r) z₀ 𝓛.c
    (Finset.univ.map (aux_decl_202 𝓛)) (aux_sym_2690 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [aux_sym_1515]; exact het)
  set T := Finset.univ.map (aux_decl_202 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [aux_sym_5167.V.AuxStruct13.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : ℚ, algebraMap ℚ K' q ∈ z'.A ∧ z'.val (algebraMap ℚ K' q) = q := fun q => by
    have := hF q trivial; simpa [aux_sym_5167.V.AuxStruct13.val, z₀] using this
  let aux_sym_3147 : ℚ → z'.A := fun q => ⟨algebraMap ℚ K' q, (hq q).1⟩
  have h_step_290 : ∀ q, z'.φ (aux_sym_3147 q) = q := fun q => by rw [hφ]; exact (hq q).2
  have h_step_7963 : mvpolyFinsetAevalDef_14 T (fun i => subst 𝓛.c (aux_sym_2690 𝓛 i)) x' := by
    refine of_mvpoly_ring_hom_lem_23 z'.A z'.φ 𝓛.c (aux_sym_3147 ∘ 𝓛.c) (fun k => rfl) (fun k => h_step_290 _) T (aux_sym_2690 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← aux_sym_9093]
    exact aux_sym_6647 i hi
  have h_step_33993 : AlgebraicIndependent ℚ (x' ∘ aux_decl_202 𝓛) :=
    hind.comp (fun j => ⟨aux_decl_202 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (aux_decl_202 𝓛).injective (congrArg Subtype.val h))
  have h_step_17762 : ∀ i, aux_sym_388 g (aux_sym_2690 𝓛 i) := by
    rintro (i | i)
    · exact AuxNs3435.aux_sym_10023 (hsize.2.1 i) _
    · exact hsize.2.2 i
  obtain ⟨γ', _, c', j, θ, W, B, A', h_step_51578, hθ, h_step_39649, h_step_16121, h_step_51502, h_step_16576, hgen⟩ := h_step_17875 g 𝓛.s ℚ K' 𝓛.γ (σ ⊕ Fin r) 𝓛.c
    (aux_decl_202 𝓛) (aux_sym_2690 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 h_step_17762 h_step_7963 h_step_33993
  obtain ⟨h_step_30850, aux_sym_2099, hB0, hAx⟩ := hgen
  set h_step_43419 := aux_sym_636 (algebraMap ℚ K' ∘ c') x' θ with h_step_11649
  set ϑ : ℚ := aux_sym_636 c' x θ with aux_sym_4395
  let aux_sym_10311 : γ' → z'.A := fun k => aux_sym_3147 (c' k)
  let h_step_43996 : z'.A := aux_sym_636 aux_sym_10311 xA θ
  have hsub : ∀ P, ((mvpolyPolyEvalDef_14 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) h_step_43996 P : z'.A) : K') =
      mvpolyPolyEvalDef_14 (algebraMap ℚ K' ∘ c') (x' ∘ aux_decl_202 𝓛) h_step_43419 P := fun P => by
    have h1 := eq_of_mvpoly_poly_lem_26 z'.A.subtype aux_sym_10311 (xA ∘ aux_decl_202 𝓛) h_step_43996 P
    have h2 := of_mvpoly_lem_168 z'.A.subtype aux_sym_10311 xA θ
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2]; rfl
  have h_step_54585 : z'.φ ∘ aux_sym_10311 = c' := funext fun k => h_step_290 _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (mvpolyPolyEvalDef_14 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) h_step_43996 P) = mvpolyPolyEvalDef_14 c' t ϑ P := fun P => by
    rw [eq_of_mvpoly_poly_lem_26, of_mvpoly_lem_168, h_step_54585, ← Function.comp_assoc, hxφ]; rfl
  have h_step_4023 : ∀ P, mvpolyPolyEvalDef_14 (algebraMap ℚ K' ∘ c') (x' ∘ aux_decl_202 𝓛) h_step_43419 P = 0 → mvpolyPolyEvalDef_14 c' t ϑ P = 0 := by
    intro P h
    have : mvpolyPolyEvalDef_14 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) h_step_43996 P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have h_step_24503 : ∀ l, mvpolyPolyEvalDef_14 c' t ϑ B * x l = mvpolyPolyEvalDef_14 c' t ϑ (A' l) := fun l => by
    have : mvpolyPolyEvalDef_14 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) h_step_43996 B * xA l = mvpolyPolyEvalDef_14 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) h_step_43996 (A' l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact hAx l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have h_step_168 : mvpolyPolyEvalDef_14 c' t ϑ W = 0 := h_step_4023 W h_step_30850
  have h_step_17400 : ∀ q, ((aux_sym_636 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) q : z'.A) : K') = aux_sym_636 (algebraMap ℚ K' ∘ c') (x' ∘ aux_decl_202 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, of_mvpoly_lem_168]; rfl
  have h_step_19035 : ∀ q, z'.φ (aux_sym_636 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) q) = aux_sym_636 c' t q := fun q => by
    rw [of_mvpoly_lem_168, h_step_54585, ← Function.comp_assoc, hxφ]; rfl
  have h_step_13691 : 1 ≤ 𝓛.aux_decl_136 := by
    unfold AuxNs455.aux_decl_136
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => AuxNs1589.aux_sym_6339 (𝓛.c k)
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * 𝓛.aux_decl_136 := h_step_51578.2.2
  have hsum' : 1 + ∑ k, ht (c' k) ≤ (1 + G g * G g) * 𝓛.aux_decl_136 := by
    have h1 : ∑ k, ht (c' k) ≤ card γ' * (G g * 𝓛.aux_decl_136) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => hc' k
    have hcard : (card γ' : ℝ) ≤ G g := by exact_mod_cast h_step_51578.2.1
    have h0 : (0 : ℝ) ≤ G g * 𝓛.aux_decl_136 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have hb := aux_le_lem_7134 aux_sym_5024 g
  have hmono := aux_sym_5024.1.1
  have hrel : ∀ n b, G g ≤ n → n ≤ G (G g) → AuxNs4315 n b →
      mvpolyPolyEvalDef_14 (algebraMap ℚ K' ∘ c') (x' ∘ aux_decl_202 𝓛) h_step_43419 b ≠ 0 →
      mvpolyPolyEvalDef_14 c' t ϑ b = 0 → mvpolyDef_257 (G' g) (G' g * 𝓛.aux_decl_136) t := by
    intro n b hn1 hn2 hb' aux_sym_8036 hz
    obtain ⟨q, b'', hqb, -, aux_sym_2439, h_step_12378⟩ := hInv n K' γ' (Fin 𝓛.s) _ _ h_step_43419 W b h_step_16576 (of_mvpoly_poly_lem_7 h_step_39649 hn1) hb'
      h_step_30850 aux_sym_2099 aux_sym_8036
    have hqt : aux_sym_636 c' t q = 0 := by
      have e1 : aux_sym_636 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) q = mvpolyPolyEvalDef_14 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) h_step_43996 b'' * mvpolyPolyEvalDef_14 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) h_step_43996 b :=
        Subtype.ext (by push_cast; rw [h_step_17400, hsub, hsub]; exact h_step_12378)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, h_step_19035] at e2
    obtain ⟨H, h0, hd, hc, hz'⟩ := sum_of_mvpoly_alg_hom_lem_2 h_step_26224 c' hqb aux_sym_2439 hqt
    have h_step_49339 : G (G n) ≤ G (G (G (G g))) := hmono (hmono hn2)
    refine ⟨H, h0, hd.trans ((hmono hn2).trans hb.2.1), fun α => (hc α).trans ?_, hz'⟩
    calc (G (G n) : ℝ) * (1 + ∑ k, ht (c' k)) ≤ G (G (G (G g))) * ((1 + G g * G g) * 𝓛.aux_decl_136) :=
          mul_le_mul (by exact_mod_cast h_step_49339) hsum'
            (by have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => AuxNs1589.aux_sym_6339 (c' k); linarith)
            (by positivity)
      _ = ((G (G (G (G g))) * (1 + G g * G g) : ℕ) : ℝ) * 𝓛.aux_decl_136 := by push_cast; ring
      _ ≤ G' g * 𝓛.aux_decl_136 := mul_le_mul_of_nonneg_right (by exact_mod_cast hb.1) (by linarith)
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap ℚ K').injective
  have h_step_51979 := aux_le_lem_4667 aux_sym_5024.1 (G g)
  have h_step_47354 : g ≤ G g := by nlinarith [aux_le_lem_4667 aux_sym_5024.1 g]
  by_cases h_step_37778 : mvpolyPolyEvalDef_14 c' t ϑ B = 0
  · exact Or.inl (hrel (G g) B le_rfl (by nlinarith) h_step_16121 hB0 h_step_37778)
  by_cases h_step_52757 : mvpolyPolyEvalDef_14 c' t ϑ (Polynomial.derivative W) = 0
  · exact Or.inl (hrel (2 * G g) _ (by omega) (by nlinarith) (poly_of_mvpoly_lem h_step_39649)
      (aux_ne_zero_lem_14 _ _ _ h_step_16576 h_step_30850 aux_sym_2099) h_step_52757)
  right
  have h_step_40667 : AuxNs1544.aux_sym_271 ⟨W, B, A', h_step_16576⟩ c' t ϑ = x :=
    funext fun l => by rw [AuxNs1544.aux_sym_271, ← h_step_24503 l, mul_div_cancel_left₀ _ h_step_37778]
  have h_step_46986 : ∀ i, aux_sym_388 g (ρ i) := fun i => of_mvpoly_lem_107 Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : AuxNs1544.AuxNs315 ⟨W, B, A', h_step_16576⟩ c' t ϑ := ⟨h_step_168, h_step_52757, fun l => by rw [h_step_40667]; exact h_step_31185.ne_zero l⟩
  have h_step_55826 : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := aux_sym_6647 (.inr i) (by simp [hT, aux_decl_202])
    simpa [aux_sym_2690, hρ i, aeval_rename] using this
  refine ⟨γ', inferInstance, ⟨W, B, A', h_step_16576⟩, c', ϑ, ⟨h_step_51578.2.1.trans hb.2.2, of_mvpoly_poly_lem_7 h_step_39649 hb.2.2,
    of_mvpoly_poly_lem_7 h_step_16121 hb.2.2, fun l => of_mvpoly_poly_lem_7 (h_step_51502 l) hb.2.2,
    fun i => AuxNs3435.aux_sym_6714 (le_trans h_step_47354 hb.2.2) (h_step_46986 i)⟩, fun k => (hc' k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hb.2.2) (by linarith)),
    of_mvpoly_alg_hom_lem_7 _ ρ c' 𝓛.e x' h_step_43419 h_step_33993 aux_sym_2099 h_step_30850 hB0 hAx h_step_55826, hreg, h_step_40667,
    ⟨θ, 1, AuxNs3435.aux_sym_6714 hb.2.2 hθ, ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by
      simp [ϑ, aux_sym_636, aeval_def]⟩, ?_, ?_⟩
  · refine hS σ r 𝓛 x V A γ' ⟨W, B, A', h_step_16576⟩ c' j ϑ h_step_51578.1 h_step_31185 hreg h_step_40667 ?_
    intro S _ _ t' θ h_step_15602 h_step_53770
    let A₂ : γ' ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B * Polynomial.C (X (.inl k))) A'
    have h_step_51812 : (fun l => mvpolyPolyEvalDef_14 (algebraMap ℚ K' ∘ c') (x' ∘ aux_decl_202 𝓛) h_step_43419 (A₂ l) /
        mvpolyPolyEvalDef_14 (algebraMap ℚ K' ∘ c') (x' ∘ aux_decl_202 𝓛) h_step_43419 B) = Sum.elim (algebraMap ℚ K' ∘ c') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, mvpolyPolyEvalDef_14, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hB0 ⊢
        rw [mul_div_cancel_left₀ _ hB0]; simp [aux_sym_636]
      · simp only [A₂, Sum.elim_inr]; rw [← hAx l, mul_div_cancel_left₀ _ hB0]
    have h_step_3218 : (fun l => mvpolyPolyEvalDef_14 (algebraMap ℚ S ∘ c') t' θ (A₂ l) *
        Ring.inverse (mvpolyPolyEvalDef_14 (algebraMap ℚ S ∘ c') t' θ B)) = Sum.elim (algebraMap ℚ S ∘ c')
          (fun l => mvpolyPolyEvalDef_14 (algebraMap ℚ S ∘ c') t' θ (A' l) *
            Ring.inverse (mvpolyPolyEvalDef_14 (algebraMap ℚ S ∘ c') t' θ B)) := by
      funext l
      rcases l with k | l
      · have aux_sym_6589 := Ring.mul_inverse_cancel _ h_step_53770
        simp only [A₂, Sum.elim_inl, mvpolyPolyEvalDef_14, Polynomial.eval₂_mul, Polynomial.eval₂_C] at aux_sym_6589 ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B), mul_assoc, aux_sym_6589, mul_one]; simp [aux_sym_636]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (aux_decl_202 𝓛)
      · exact Or.inr hi
      left
      have h_step_53039 : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have aux_sym_706 : aeval (Sum.elim (algebraMap ℚ K' ∘ c') x') (rename (Sum.map j id) (aux_sym_2690 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap ℚ K' ∘ c') x' ∘ Sum.map j id = Sum.elim (algebraMap ℚ K' ∘ 𝓛.c) x' := by
          funext l; rcases l with k | l
          · simp [← h_step_51578.1]
          · rfl
        rw [heq]; exact aux_sym_6647 i h_step_53039
      have hgen : mvpolyPolyEvalDef_14 (algebraMap ℚ K' ∘ c') (x' ∘ aux_decl_202 𝓛) h_step_43419
          (aux_decl_544 B A₂ (rename (Sum.map j id) (aux_sym_2690 𝓛 i))) = 0 := by
        rw [mvpoly_aeval_lem_29 _ _ _ _ _ _ hB0, h_step_51812, aux_sym_706, mul_zero]
      have h := alg_hom_eq_zero_of_mvpoly_poly_lem c' h_step_33993 h_step_16576 aux_sym_2099 h_step_30850 hgen t' θ h_step_15602
      rw [mvpoly_aeval_eq_of_poly_lem_7 _ _ _ _ _ _ h_step_53770, h_step_3218] at h
      exact (h_step_53770.pow _).mul_right_eq_zero.1 h
    · have hgen : mvpolyPolyEvalDef_14 (algebraMap ℚ K' ∘ c') (x' ∘ aux_decl_202 𝓛) h_step_43419
          (A' (aux_decl_202 𝓛 i) - B * Polynomial.C (X (.inr i))) = 0 := by
        have := hAx (aux_decl_202 𝓛 i)
        simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [aux_sym_636]
      have h := alg_hom_eq_zero_of_mvpoly_poly_lem c' h_step_33993 h_step_16576 aux_sym_2099 h_step_30850 hgen t' θ h_step_15602
      simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have aux_sym_6589 := Ring.mul_inverse_cancel _ h_step_53770
      simp only [mvpolyPolyEvalDef_14] at aux_sym_6589 ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, aux_sym_6589, one_mul]
      simp [aux_sym_636]
  · intro E _ _ z t₀ h_step_41793 h hz h_step_5172 h_step_37728
    exact hP a G G' aux_sym_5024 h_step_26224 hInv γ' σ K' 𝓛.s r g ⟨W, B, A', h_step_16576⟩ ρ c' (x' ∘ aux_decl_202 𝓛) h_step_43419 t ϑ 𝓛.aux_decl_136
      ha ⟨h_step_51578.2.1, h_step_39649, h_step_16121, h_step_51502, fun i => AuxNs3435.aux_sym_6714 h_step_47354 (h_step_46986 i)⟩ h_step_13691 hc' h_step_33993
      h_step_30850 aux_sym_2099 hreg E z t₀ h_step_41793 h hz h_step_5172 h_step_37728

end NumberFieldMvpolyNs15
end aux_sym_5167.V.AuxNs391
