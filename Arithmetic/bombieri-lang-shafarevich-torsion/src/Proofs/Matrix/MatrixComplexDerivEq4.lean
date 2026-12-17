import Proofs.Matrix.MatrixComplexDerivEq8
import Proofs.Matrix.MatrixDetComplex16
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace aux_sym_7646.aux_sym_8701.AuxNs4602
open aux_sym_4884
variable {n r : ℕ} {Z Y : AuxNs6851 (r * n)} {X : AuxNs6851 n} (π : Y.M ≃ₜ (Fin r → X.M)) (ψ : Fin r → Z.M → X.M)

def up (z : Z.M) : Y.M := π.symm fun i => ψ i z
theorem aux_sym_9054 (z : Z.M) (i : Fin r) : π (up π ψ z) i = ψ i z := congrFun (π.apply_symm_apply _) i
theorem aux_decl_322 (c : AuxStruct121 (r * n) Z.M) (c' : Fin r → AuxStruct121 n X.M) :
    aux_decl_367 (up π ψ) c (mk π c') = fun y => aux_sym_229 fun i => aux_decl_969 (ψ i) c (c' i) y :=
  funext fun y => congrArg aux_sym_229 (funext fun i => congrArg (c' i) (aux_sym_9054 π ψ (c.symm y) i))
theorem aux_sym_208 {c' : Fin r → AuxStruct121 n X.M} {z : Z.M} (h : ∀ i, ψ i z ∈ (c' i).source) : up π ψ z ∈ (mk π c').source :=
  (aux_lem_32716 π c').aux_sym_208.2 fun i => by rw [aux_sym_9054]; exact h i
theorem aux_decl_152 {f : Fin r → E (r * n) → E n} {y : E (r * n)} (h : ∀ i, complexEventuallyNhdsDef_25 (f i) y) : complexEventuallyNhdsDef_25 (fun y => aux_sym_229 fun i => f i y) y :=
  (eventually_all.2 h).mono fun z q => (aux_sym_8722 ℂ).differentiableAt.comp z (differentiableAt_pi.2 q)

variable {π ψ}
theorem rel (C : AuxStruct12) (hp : SumStruct X Y π) {F : Z.M → ℂ} (o : aux_decl_277 (up π ψ) F) {μ : Z.M → E (r * n) →L[ℝ] E (r * n)}
    {ν : X.M → E n →L[ℝ] E n} {ν' : Y.M → E (r * n) →L[ℝ] E (r * n)}
    (h : ∀ (c : Fin r → AuxStruct121 n X.M) c' (W : Fin r → E n → E n) y, auxDef_9062 π c c' → (∀ i, aux_sym_57 ν (c i) (W i) (π y i)) →
      aux_sym_57 ν' c' (fun z => aux_sym_229 fun i => W i (aux_decl_365 z i)) y) (R : derivDef_4 ψ μ ν) : AuxNs2918 (up π ψ) μ ν' := by
  obtain ⟨k, w, hw⟩ := R
  refine ⟨fun y => ?_, fun z => aux_sym_229 fun i => w i z, fun z => ?_⟩
  · choose c W q using fun i => k (π y i)
    exact ⟨_, _, h c _ W y (aux_lem_32716 π c) q⟩
  obtain ⟨c, W, l, q⟩ := hw z
  choose c' W' l' q using q
  have aux_sym_1247 := h c' _ W' (up π ψ z) (aux_lem_32716 π c') fun i => by rw [aux_sym_9054]; exact l' i
  have p : Pair (up π ψ) c (mk π c') z := ⟨l.1, aux_sym_1247.1, l.2.1, aux_sym_1247.2.1⟩
  refine ⟨c, _, W, _, l, aux_sym_1247, ((AuxNs459.nhds_of_eventually_lem l.2.1 ?_).eventually_nhds.and (aux_decl_152 q)).mono fun y e => e.2.congr_of_eventuallyEq e.1⟩
  filter_upwards [AuxNs459.aux_decl_609 o.1 p] with x a
  have d := ((AuxNs459.aux_sym_3635 C o a).restrictScalars ℝ).hasFDerivAt
  have e1 : ∀ i, aux_decl_969 (ψ i) c (c' i) = aux_sym_1102 ℝ i ∘ aux_decl_367 (up π ψ) c (mk π c') := fun i => by
    rw [aux_decl_322]; exact funext fun y => (aux_eq_lem_333 (fun i => aux_decl_969 (ψ i) c (c' i) y) i).symm
  have e2 : ∀ i, fderiv ℝ (aux_decl_969 (ψ i) c (c' i)) (c x) (W (c x)) = aux_decl_365 (fderiv ℝ (aux_decl_367 (up π ψ) c (mk π c')) (c x) (W (c x))) i := fun i => by
    rw [e1, ((aux_sym_1102 ℝ i).hasFDerivAt.comp _ d).fderiv]; rfl
  have aux_sym_7858 : ∀ i, aux_decl_969 (ψ i) c (c' i) (c x) = c' i (π (up π ψ x) i) := fun i => by
    rw [aux_sym_9054]; exact congrArg (fun x => c' i (ψ i x)) (c.left_inv a.2.2.1)
  have aux_sym_6106 : ∀ y, aux_sym_5976 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y) := fun y => ⟨(hp.aux_sym_6106 y).1, (hp.aux_sym_6106 y).2⟩
  simp only [e2, aux_sym_7858]
  rw [AuxNs459.aux_decl_951 a.2.2.1, (aux_eq_lem_12503 aux_sym_6106 (aux_lem_32716 π c') (fun i => (l' i).1) a.2.2.2).2, aux_eq_lem_305]
  simp only [aux_eq_lem_333, (aux_lem_32716 π c').at a.2.2.2]
  conv_lhs => rw [← aux_eq_lem_12236 (fderiv ℝ (aux_decl_367 (up π ψ) c (mk π c')) (c x) (W (c x)))]
  rfl
end aux_sym_7646.aux_sym_8701.AuxNs4602

namespace aux_sym_7646.aux_sym_8701
open AuxNs4602 aux_sym_4033.aux_sym_8701 in
theorem aux_lem_9159 : AuxStruct12 → detComplexDerivDef_9 → auxDef_1661 → auxDef_5323 → detComplexDerivDef_3 → detComplexListDef_2 → complexListDef_5 := fun C _ aux_sym_9551 pl aux_sym_2701 aux_sym_8942 n r m G => by
  obtain ⟨C₀, c1, hC⟩ := aux_sym_8942 (r * n) (Fin m → ℂ) G
  refine ⟨C₀ * ((r * n : ℕ) : ℝ), by positivity, fun Z X K ψ Ω k b j μ ν a aux_sym_7136 fb h => ?_⟩
  rcases j with _ | j
  · simp
  obtain ⟨Y, π, hp⟩ := aux_sym_9551 n r X
  obtain ⟨p1, p2⟩ := pl n r X Y π hp
  choose ν' n1 aux_sym_6544 using p2
  obtain ⟨F, o, rfl⟩ := aux_sym_2701 (r * n) Z Y (up π ψ) Ω (π.symm.continuous.comp (continuous_pi aux_sym_7136.1)) fun z => by
    obtain ⟨c, c', f, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := aux_sym_7136.2 z
    refine ⟨c, aux_sym_4884.mk π c', f, ⟨a1, ((p1 c').2 _ (aux_sym_4884.aux_lem_32716 π c') fun i => (aux_sym_6438 i).1).1, a2, aux_sym_208 π ψ fun i => (aux_sym_6438 i).2.1⟩, ?_⟩
    rw [aux_decl_322]
    exact ⟨aux_decl_152 fun i => (aux_sym_6438 i).2.2, a3, aux_sym_6135⟩
  have q := hC Z Y K _ F k b (List.ofFn fun i => (μ i, ν' (ν i))) a o fb (List.forall_mem_ofFn_iff.2 fun i =>
    ⟨AuxNs4602.rel C hp o (n1 _) (h i).1, (h i).2.1, aux_sym_6544 _ a (h i).2.2⟩)
  rw [List.map_ofFn, List.length_ofFn] at q
  refine q.trans (mul_le_mul_of_nonneg_right ?_ (by unfold aux_sym_1914; positivity))
  rw [mul_assoc, mul_pow C₀, mul_pow (C₀ ^ _), ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 2]
  refine mul_le_mul_of_nonneg_right (le_self_pow₀ c1 (by omega)) ?_
  rw [pow_mul]
  exact sq_nonneg _
end aux_sym_7646.aux_sym_8701
