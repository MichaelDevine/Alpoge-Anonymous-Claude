import Proofs.Measure.MeasurableMeasureIntegrable23
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_10280
variable {n : ℕ} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F'] [IsScalarTower ℝ ℂ F']

def aux_decl_444 (c : ℂ) (j : Fin n) : (E n →L[ℝ] F) →L[ℝ] F :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ F (Pi.single j 1) + c • ContinuousLinearMap.apply ℝ F (Pi.single j I))
theorem complex_eq_lem_378 (c : ℂ) (j : Fin n) (L : E n →L[ℝ] F) : aux_decl_444 c j L = (1 / 2 : ℂ) • (L (Pi.single j 1) + c • L (Pi.single j I)) := rfl
def aux_decl_266 (c : ℂ) (j : Fin n) (f : E n → F) (y : E n) : F := aux_decl_444 c j (fderiv ℝ f y)

variable {c c' : ℂ} {j k : Fin n} {f : E n → F} {y : E n}

theorem aux_sym_3635 {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E n → X} (h : ContDiffAt ℝ ∞ f y) : HasFDerivAt f (fderiv ℝ f y) y :=
  (h.differentiableAt (by simp)).hasFDerivAt
theorem deriv_of_norm_lem {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E n → X} (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fderiv ℝ f) y :=
  h.fderiv_right (m := ∞) le_rfl
theorem of_complex_lem_351 (T : F →L[ℂ] F') (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => T (f z)) y :=
  (T.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem of_complex_lem_291 {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => φ z • f z) y := hφ.smul h
theorem aux_lem_14505 (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (aux_decl_266 c j f) y :=
  (aux_decl_444 (F := F) c j).contDiff.contDiffAt.comp y (deriv_of_norm_lem h)

theorem eq_of_complex_lem_44 (T : F →L[ℂ] F') (h : ContDiffAt ℝ ∞ f y) : aux_decl_266 c j (fun z => T (f z)) y = T (aux_decl_266 c j f y) := by
  have e : fderiv ℝ (fun z => T (f z)) y = (T.restrictScalars ℝ).comp (fderiv ℝ f y) :=
    ((T.restrictScalars ℝ).hasFDerivAt.comp y (aux_sym_3635 h)).fderiv
  rw [aux_decl_266, e, aux_decl_266, complex_eq_lem_378, complex_eq_lem_378, map_smul, map_add, map_smul]
  rfl

theorem sum_lem_263 {J : Type} [Fintype J] {g : J → E n → F} (h : ∀ s, ContDiffAt ℝ ∞ (g s) y) :
    aux_decl_266 c j (fun z => ∑ s, g s z) y = ∑ s, aux_decl_266 c j (g s) y := by
  rw [aux_decl_266, (HasFDerivAt.fun_sum fun s _ => aux_sym_3635 (h s)).fderiv, map_sum]
  rfl

theorem aux_lem_10219 {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    aux_decl_266 c j (fun z => φ z • f z) y = φ y • aux_decl_266 c j f y + aux_decl_266 c j φ y • f y := by
  rw [aux_decl_266, ((aux_sym_3635 hφ).fun_smul (aux_sym_3635 h)).fderiv]
  simp only [aux_decl_266, complex_eq_lem_378, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  module

theorem aux_eq_lem_5573 [CompleteSpace F] (h : ContDiffAt ℝ ∞ f y) : aux_decl_266 c j (aux_decl_266 c' k f) y = aux_decl_266 c' k (aux_decl_266 c j f) y := by
  have e : ∀ c j, fderiv ℝ (aux_decl_266 c j f) y = (aux_decl_444 c j).comp (fderiv ℝ (fderiv ℝ f) y) := fun c j =>
    ((aux_decl_444 (F := F) c j).hasFDerivAt.comp y (aux_sym_3635 (deriv_of_norm_lem h))).fderiv
  have s := (h.isSymmSndFDerivAt (by simp)).eq
  rw [aux_decl_266, e, aux_decl_266, e]
  simp only [complex_eq_lem_378, ContinuousLinearMap.comp_apply]
  rw [s (Pi.single k 1) (Pi.single j 1), s (Pi.single k 1) (Pi.single j I), s (Pi.single k I) (Pi.single j 1), s (Pi.single k I) (Pi.single j I)]
  module

theorem aux_decl_412 (L : E n →L[ℝ] F) (X : E n) : L X = ∑ j, X j • aux_decl_444 (-I) j L + ∑ j, starRingEnd ℂ (X j) • aux_decl_444 I j L := by
  have e : X = ∑ j, ((X j).re • (Pi.single j 1 : E n) + (X j).im • (Pi.single j I : E n)) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib]
  conv_lhs => rw [e, map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, complex_eq_lem_378, complex_eq_lem_378, ← algebraMap_smul ℂ (X j).re, ← algebraMap_smul ℂ (X j).im]
  match_scalars <;> apply Complex.ext <;> simp <;> ring

theorem sum_eq_lem_580 (ξ : E n →L[ℝ] ℂ) : ξ = ∑ j, aux_decl_444 (-I) j ξ • aux_sym_9322 j + ∑ j, aux_decl_444 I j ξ • aux_sym_4629 (aux_sym_9322 j) := by
  refine ContinuousLinearMap.ext fun X => ?_
  rw [aux_decl_412 ξ X]
  simp [aux_sym_9322, aux_sym_4629, mul_comm]

theorem aux_eq_lem_14156 (X : E n →L[ℝ] E n) (j : Fin n) : aux_sym_9322 j ∘L aux_sym_19 X = ∑ k, aux_decl_444 I k (aux_sym_9322 j ∘L X) • aux_sym_4629 (aux_sym_9322 k) := by
  have a1 : ∀ k : Fin n, I • (Pi.single k 1 : E n) = Pi.single k I := fun k => by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have a2 : ∀ k : Fin n, I • (Pi.single k I : E n) = -Pi.single k 1 := fun k => by rw [← Pi.single_smul', smul_eq_mul, I_mul_I, Pi.single_neg]
  have a3 : ∀ w, (aux_sym_9322 j ∘L aux_sym_19 X) w = (1 / 2 : ℂ) * (X w j + I * X (I • w) j) := fun w => by simp [aux_sym_9322, aux_sym_19, aux_sym_5531]; ring
  have aux_sym_6438 : ∀ w, (aux_sym_9322 j ∘L X) w = X w j := fun _ => rfl
  have h1 : ∀ k, aux_decl_444 (-I) k (aux_sym_9322 j ∘L aux_sym_19 X) = 0 := fun k => by
    rw [complex_eq_lem_378, a3, a3, a1, a2, map_neg, Pi.neg_apply]
    simp only [smul_eq_mul]
    linear_combination (1 / 4 * X (Pi.single k 1) j) * I_mul_I
  have h2 : ∀ k, aux_decl_444 I k (aux_sym_9322 j ∘L aux_sym_19 X) = aux_decl_444 I k (aux_sym_9322 j ∘L X) := fun k => by
    rw [complex_eq_lem_378, complex_eq_lem_378, a3, a3, aux_sym_6438, aux_sym_6438, a1, a2, map_neg, Pi.neg_apply]
    simp only [smul_eq_mul]
    linear_combination (-1 / 4 * X (Pi.single k 1) j) * I_mul_I
  rw [sum_eq_lem_580 (aux_sym_9322 j ∘L aux_sym_19 X)]
  simp only [h1, h2, zero_smul, Finset.sum_const_zero, zero_add]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem aux_sym_3752 {J : Type} [Fintype J] (u : J → J → F) (h : ∀ s t, u s t = -u t s) : ∑ s, ∑ t, u s t = 0 := by
  have e : ∑ s, ∑ t, u s t = -∑ s, ∑ t, u s t := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => h t s
  have e2 : (2 : ℂ) • ∑ s, ∑ t, u s t = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 e
  exact (smul_eq_zero.1 e2).resolve_left two_ne_zero

section gen
variable {J : Type} [Fintype J] (A : J → F →L[ℂ] F) (κ : J → ℂ) (ι : J → Fin n)
def aux_sym_235 (f : E n → F) (y : E n) : F := ∑ s, A s (aux_decl_266 (κ s) (ι s) f y)

theorem aux_lem_31455 (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (aux_sym_235 A κ ι f) y := ContDiffAt.sum fun s _ => of_complex_lem_351 (A s) (aux_lem_14505 h)
theorem sum_eq_of_complex_lem_74 (T : F →L[ℂ] F) (h : ContDiffAt ℝ ∞ f y) : aux_sym_235 A κ ι (fun z => T (f z)) y = ∑ s, A s (T (aux_decl_266 (κ s) (ι s) f y)) :=
  Finset.sum_congr rfl fun s _ => by rw [eq_of_complex_lem_44 T h]
theorem sum_eq_lem_601 {J' : Type} [Fintype J'] {g : J' → E n → F} (h : ∀ s, ContDiffAt ℝ ∞ (g s) y) :
    aux_sym_235 A κ ι (fun z => ∑ s, g s z) y = ∑ s, aux_sym_235 A κ ι (g s) y := by
  simp only [aux_sym_235, sum_lem_263 h, map_sum]
  exact Finset.sum_comm
theorem aux_eq_lem_6298 {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    aux_sym_235 A κ ι (fun z => φ z • f z) y = φ y • aux_sym_235 A κ ι f y + ∑ s, aux_decl_266 (κ s) (ι s) φ y • A s (f y) := by
  simp only [aux_sym_235, aux_lem_10219 hφ h, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]
theorem eq_of_nhds_lem_6 {g : E n → F} (h : f =ᶠ[𝓝 y] g) : aux_sym_235 A κ ι f y = aux_sym_235 A κ ι g y := by
  simp only [aux_sym_235, aux_decl_266, h.fderiv_eq]
theorem eq_of_complex_lem_807 (T : F →L[ℂ] F) (w : ℂ) (hT : ∀ s, T * A s - A s * T = w • A s) (h : ContDiffAt ℝ ∞ f y) :
    T (aux_sym_235 A κ ι f y) - aux_sym_235 A κ ι (fun z => T (f z)) y = w • aux_sym_235 A κ ι f y := by
  rw [sum_eq_of_complex_lem_74 A κ ι T h, aux_sym_235, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun S : F →L[ℂ] F => S (aux_decl_266 (κ s) (ι s) f y)) (hT s)
theorem sum_eq_of_complex_lem_64 (T : F →L[ℂ] F) (w : J → ℂ) (hT : ∀ s, A s * T + T * A s = w s • 1) (h : ContDiffAt ℝ ∞ f y) :
    T (aux_sym_235 A κ ι f y) + aux_sym_235 A κ ι (fun z => T (f z)) y = ∑ s, w s • aux_decl_266 (κ s) (ι s) f y := by
  rw [sum_eq_of_complex_lem_74 A κ ι T h, aux_sym_235, map_sum, add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun S : F →L[ℂ] F => S (aux_decl_266 (κ s) (ι s) f y)) (hT s)
theorem eq_of_complex_lem_738 (T : F →L[ℂ] F) (hT : ∀ s, A s * T + T * A s = 0) (h : ContDiffAt ℝ ∞ f y) :
    aux_sym_235 A κ ι (fun z => T (f z)) y = -T (aux_sym_235 A κ ι f y) := by
  have := sum_eq_of_complex_lem_64 A κ ι T 0 (fun s => by rw [hT, Pi.zero_apply, zero_smul]) h
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at this
  exact eq_neg_of_add_eq_zero_right this
theorem aux_eq_zero_lem_1798 [CompleteSpace F] (hA : ∀ s t, A s * A t + A t * A s = 0) (h : ContDiffAt ℝ ∞ f y) : aux_sym_235 A κ ι (aux_sym_235 A κ ι f) y = 0 := by
  have e := sum_eq_lem_601 A κ ι (g := fun s z => A s (aux_decl_266 (κ s) (ι s) f z)) fun s => of_complex_lem_351 (A s) (aux_lem_14505 h)
  refine e.trans ?_
  simp only [fun s => sum_eq_of_complex_lem_74 A κ ι (A s) (aux_lem_14505 (c := κ s) (j := ι s) h)]
  refine aux_sym_3752 _ fun s t => ?_
  rw [aux_eq_lem_5573 h]
  exact eq_neg_of_add_eq_zero_left (congrArg (fun S : F →L[ℂ] F => S _) (hA t s))
theorem sum_eq_of_complex_lem_88 (hA : ∀ s t, A s * A t + A t * A s = 0) {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    aux_sym_235 A κ ι (fun z => ∑ t, aux_decl_266 (κ t) (ι t) φ z • A t (f z)) y = -∑ t, aux_decl_266 (κ t) (ι t) φ y • A t (aux_sym_235 A κ ι f y) := by
  rw [sum_eq_lem_601 A κ ι fun t => of_complex_lem_291 (aux_lem_14505 hφ) (of_complex_lem_351 (A t) h)]
  have e : ∀ t, aux_sym_235 A κ ι (fun z => aux_decl_266 (κ t) (ι t) φ z • A t (f z)) y =
      -(aux_decl_266 (κ t) (ι t) φ y • A t (aux_sym_235 A κ ι f y)) + ∑ s, aux_decl_266 (κ s) (ι s) (aux_decl_266 (κ t) (ι t) φ) y • A s (A t (f y)) := fun t => by
    rw [aux_eq_lem_6298 A κ ι (aux_lem_14505 hφ) (of_complex_lem_351 (A t) h), eq_of_complex_lem_738 A κ ι (A t) (fun s => hA s t) h, smul_neg]
  refine (Finset.sum_congr rfl fun t _ => e t).trans ?_
  rw [Finset.sum_add_distrib, aux_sym_3752, add_zero, Finset.sum_neg_distrib]
  intro s t
  rw [aux_eq_lem_5573 hφ, ← smul_neg]
  congr 1
  exact eq_neg_of_add_eq_zero_left (congrArg (fun S : F →L[ℂ] F => S _) (hA t s))
end gen

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V)
def aux_sym_6817 : Fin n ⊕ Fin n → E n →L[ℝ] ℂ := Sum.elim aux_sym_9322 fun j => aux_sym_4629 (aux_sym_9322 j)
def aux_sym_5702 : Fin n ⊕ Fin n → ℂ := Sum.elim (fun _ => -I) fun _ => I
theorem aux_eq_lem_15258 : G.sumDef_89 = aux_sym_235 G.a (fun _ => -I) id := by
  funext f y
  exact Finset.sum_congr rfl fun j _ => by rw [aux_decl_266, complex_eq_lem_378, aux_sym_874, neg_smul, sub_eq_add_neg]; rfl
theorem aux_lem_29184 : G.auxDef_4781 = aux_sym_235 G.b (fun _ => I) id := rfl
theorem aux_eq_lem_131 : G.aux_sym_6275 = aux_sym_235 (fun s => G.e (aux_sym_6817 s)) aux_sym_5702 (Sum.elim id id) := by
  funext f y
  rw [AuxNs3443.aux_sym_6275, aux_eq_lem_15258, aux_lem_29184, aux_sym_235, aux_sym_235, aux_sym_235, Fintype.sum_sum_type]
  rfl
theorem aux_sym_3761 (φ : E n → ℂ) (z : E n) (u : V) : G.e (fderiv ℝ φ z) u = ∑ t, aux_decl_266 (aux_sym_5702 t) (Sum.elim id id t) φ z • G.e (aux_sym_6817 t) u := by
  conv_lhs => rw [sum_eq_lem_580 (fderiv ℝ φ z)]
  rw [Fintype.sum_sum_type]
  simp only [map_add, map_sum, map_smul, add_apply, sum_apply, smul_apply]
  rfl
theorem deriv_sum_eq_lem {W : E n → E n} {z : E n} (h : DifferentiableAt ℝ W z) (u : V) :
    G.aux_sym_1211 (fderiv ℝ W z) u = ∑ j, ∑ k, aux_decl_266 I k (fun z => W z j) z • G.b k (G.a' j u) := by
  rw [AuxNs3443.aux_sym_1211, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : fderiv ℝ (fun z => W z j) z = aux_sym_9322 j ∘L fderiv ℝ W z := ((aux_sym_9322 j).hasFDerivAt.comp z h.hasFDerivAt).fderiv
  rw [aux_eq_lem_14156, ← e]
  simp only [map_sum, map_smul, mul_apply_eq_comp, sum_apply, smul_apply]
  rfl
end aux_sym_10280
open aux_sym_10280

theorem aux_lem_8160 : detComplexNormDef → complexSumDef_33 → complexDerivSumDef := by
  intro _ aux_sym_1508 n V _ _ _ G f y h
  have := FiniteDimensional.complete ℂ V
  obtain ⟨d1, -, -, -, -, -, wt, -⟩ := aux_sym_1508 n V G
  have aux_sym_2758 : ∀ s t : Fin n ⊕ Fin n, G.e (aux_sym_6817 s) * G.e (aux_sym_6817 t) + G.e (aux_sym_6817 t) * G.e (aux_sym_6817 s) = 0 := fun s t => G.aux_sym_2758 _ _
  have aux_sym_1749 : ∀ s t, G.b s * G.b t + G.b t * G.b s = 0 := fun s t => G.aux_sym_2758 _ _
  have aux_sym_10261 : ∀ j k, G.b k * G.a' j + G.a' j * G.b k = 0 := fun j k => by
    refine (d1 (aux_sym_4629 (aux_sym_9322 k)) (Pi.single j 1)).1.trans ?_
    have : aux_sym_4629 (aux_sym_9322 k) (Pi.single j 1) - I * aux_sym_4629 (aux_sym_9322 k) (I • Pi.single j 1) = 0 := by
      simp [aux_sym_4629, aux_sym_9322, ← mul_assoc]
    rw [this, mul_zero, zero_smul]
  have n1 : G.N (G.sumDef_89 f y) - G.sumDef_89 (fun z => G.N (f z)) y = G.sumDef_89 f y := by
    rw [aux_eq_lem_15258, eq_of_complex_lem_807 _ _ _ G.N 1 (fun j => (wt j).1) h, one_smul]
  have aux_sym_6544 : G.N (G.auxDef_4781 f y) - G.auxDef_4781 (fun z => G.N (f z)) y = -G.auxDef_4781 f y := by
    rw [aux_lem_29184, eq_of_complex_lem_807 _ _ _ G.N (-1) (fun j => (wt j).2.1) h, neg_one_smul]
  refine ⟨by rw [aux_eq_lem_15258]; exact aux_lem_31455 _ _ _ h, aux_lem_31455 G.b (fun _ => I) id h, by rw [aux_eq_lem_131]; exact aux_eq_zero_lem_1798 _ _ _ aux_sym_2758 h, aux_eq_zero_lem_1798 G.b (fun _ => I) id aux_sym_1749 h,
    ?_, n1, aux_sym_6544, ?_, fun X => ?_, fun φ hφ => ⟨?_, ?_⟩, fun φ hφ => aux_eq_lem_6298 G.b (fun _ => I) id hφ h, fun W hW => ?_⟩
  · rw [AuxNs3443.aux_sym_6275, AuxNs3443.aux_sym_6275, map_add, add_sub_add_comm, n1, aux_sym_6544, sub_eq_add_neg]
  · rw [aux_eq_lem_131, eq_of_complex_lem_807 _ _ _ G.h 1 (fun s => ?_) h, one_smul]
    rcases s with j | j
    · exact (wt j).2.2.2.2.1
    · exact (wt j).2.2.2.2.2.1
  · rw [aux_eq_lem_131, sum_eq_of_complex_lem_64 _ _ _ (G.i X) (fun s => aux_sym_6817 s X) (fun s => G.aux_sym_1143 _ _) h, aux_decl_412 (fderiv ℝ f y) X, Fintype.sum_sum_type]
    rfl
  · rw [aux_eq_lem_131, aux_eq_lem_6298 _ _ _ hφ h, aux_sym_3761]
  · simp only [aux_sym_3761 G φ]
    rw [aux_eq_lem_131]
    exact sum_eq_of_complex_lem_88 _ _ _ aux_sym_2758 hφ h
  · have hj : ∀ j, ContDiffAt ℝ ∞ (fun z => W z j) y := fun j => (aux_sym_9322 j).contDiff.contDiffAt.comp y hW
    have a0 : ∀ j, aux_sym_235 G.b (fun _ => I) id (fun z => G.a' j (f z)) y = -G.a' j (aux_sym_235 G.b (fun _ => I) id f y) := fun j =>
      eq_of_complex_lem_738 _ _ _ _ (aux_sym_10261 j) h
    have aux_sym_1850 : ∀ w u, G.aux_sym_1850 w u = ∑ j, w j • G.a' j u := fun w u => by
      rw [(d1 0 w).2.2.2, sum_apply]; rfl
    rw [aux_lem_29184, deriv_sum_eq_lem G (aux_sym_3635 hW).differentiableAt, deriv_sum_eq_lem G (aux_sym_3635 hW).differentiableAt]
    constructor
    · simp only [aux_sym_1850]
      rw [sum_eq_lem_601 _ _ _ fun j => of_complex_lem_291 (hj j) (of_complex_lem_351 (G.a' j) h), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e := aux_eq_lem_6298 G.b (fun _ => I) id (hj j) (of_complex_lem_351 (G.a' j) h)
      rw [a0, smul_neg] at e
      exact (congrArg (· + _) e).trans (neg_add_cancel_comm _ _)
    · have ev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ W z :=
        ((hW.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun z hz => hz.differentiableAt one_ne_zero
      rw [eq_of_nhds_lem_6 _ _ _ (ev.mono fun z hz => deriv_sum_eq_lem G hz (f z)),
        sum_eq_lem_601 _ _ _ fun j => ContDiffAt.sum fun k _ => of_complex_lem_291 (aux_lem_14505 (hj j)) (of_complex_lem_351 (G.b k) (of_complex_lem_351 (G.a' j) h))]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine (sum_eq_of_complex_lem_88 G.b (fun _ => I) id aux_sym_1749 (hj j) (of_complex_lem_351 (G.a' j) h)).trans ?_
      simp only [a0, map_neg, smul_neg, Finset.sum_neg_distrib, neg_neg]
      rfl

end aux_sym_7646.aux_sym_8701
