import Proofs.Submodule.FinrankSubmoduleLinearMapEq10

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs1342
open aux_sym_6463.V Module IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

abbrev aux_sym_2850 (c : AuxNs4263 W f) : Type := (V : ↥(aux_decl_481 W f)) → ↥(aux_sym_2217 (c.E V.1))

theorem aux_eq_lem_5087 {V : AuxNs5 L W} (b : AuxNs364 L W) (e : b.1 = V) : ∃ P, b = ⟨V, P⟩ := by
  subst e
  exact ⟨b.2, rfl⟩

theorem aux_lem_507 (c : AuxNs4263 W f) {b : AuxNs364 L W} (hb : b.1 ∈ aux_decl_481 W f) {z : b.1.auxDef_206}
    (hz : z ∈ aux_sym_2217 (c.E b.1)) : b.2.1 (z / b.1.aux_sym_27 (c.t (b.aux_decl_367 f))) ≤ 1 := by
  have t0 : b.1.aux_sym_27 (c.t (b.aux_decl_367 f)) ≠ 0 := b.1.aux_iff_lem_786.2 (c.unit b hb)
  have hz' : b.2.1 z ≤ WithZero.exp (c.E b.1 b.2) := exp_iff_lem_10.1 hz b.2
  rw [c.closed b hb, aux_sym_360.aux_sym_61, neg_neg, WithZero.exp_log ((map_ne_zero _).2 t0)] at hz'
  rw [map_div₀]
  exact div_le_one_of_le₀ hz' zero_le

theorem aux_lem_19101 {V : AuxNs5 L W} (P : aux_sym_360 (ResidueField W) V.auxDef_206) : P.ev 0 = 0 := P.aux_sym_4299 (by simp)

variable [IsAlgClosed (ResidueField W)] [∀ V : AuxNs5 L W, aux_sym_6047 (ResidueField W) V.auxDef_206]

theorem aux_eq_lem_10476 {V : AuxNs5 L W} (P : aux_sym_360 (ResidueField W) V.auxDef_206) {z : V.auxDef_206} (hz : P.1 z ≤ 1)
    (a : ResidueField W) : P.ev (algebraMap _ _ a * z) = a * P.ev z := by
  rw [P.aux_sym_3137 (alg_hom_le_lem_19 P a) hz, P.aux_sym_4299 (a := a) (by simp)]

theorem aux_lem_15546 (c : AuxNs4263 W f) {b : AuxNs364 L W} (hb : b.1 ∈ aux_decl_481 W f) (z z' : ↥(aux_sym_2217 (c.E b.1))) :
    b.2.ev (((z + z' : ↥(aux_sym_2217 (c.E b.1))) : b.1.auxDef_206) / b.1.aux_sym_27 (c.t (b.aux_decl_367 f))) =
      b.2.ev ((z : b.1.auxDef_206) / b.1.aux_sym_27 (c.t (b.aux_decl_367 f))) + b.2.ev ((z' : b.1.auxDef_206) / b.1.aux_sym_27 (c.t (b.aux_decl_367 f))) := by
  rw [Submodule.coe_add, add_div]
  exact b.2.aux_sym_3258 (aux_lem_507 c hb z.2) (aux_lem_507 c hb z'.2)

theorem aux_lem_23868 (c : AuxNs4263 W f) {b : AuxNs364 L W} (hb : b.1 ∈ aux_decl_481 W f) (a : ResidueField W)
    (z : ↥(aux_sym_2217 (c.E b.1))) : b.2.ev (((a • z : ↥(aux_sym_2217 (c.E b.1))) : b.1.auxDef_206) / b.1.aux_sym_27 (c.t (b.aux_decl_367 f))) =
      a * b.2.ev ((z : b.1.auxDef_206) / b.1.aux_sym_27 (c.t (b.aux_decl_367 f))) := by
  rw [Submodule.coe_smul, Algebra.smul_def, mul_div_assoc]
  exact aux_eq_lem_10476 _ (aux_lem_507 c hb z.2) a

def aux_sym_3563 (c : AuxNs4263 W f) {b : AuxNs364 L W} (hb : b.1 ∈ aux_decl_481 W f) :
    ↥(aux_sym_2217 (c.E b.1)) →ₗ[ResidueField W] ResidueField W where
  toFun z := b.2.ev ((z : b.1.auxDef_206) / b.1.aux_sym_27 (c.t (b.aux_decl_367 f)))
  map_add' z z' := aux_lem_15546 c hb z z'
  map_smul' a z := aux_lem_23868 c hb a z

def linearMapFinsetDef_3 (c : AuxNs4263 W f) (N : Finset (AuxNs364 L W)) (hN : ∀ b ∈ N, b.1 ∈ aux_decl_481 W f) :
    aux_sym_2850 c →ₗ[ResidueField W] (↥N → ResidueField W) :=
  LinearMap.pi fun b : ↥N => (aux_sym_3563 c (hN _ b.2)).comp (LinearMap.proj (⟨b.1.1, hN _ b.2⟩ : ↥(aux_decl_481 W f)))

theorem eq_of_finset_lem_63 (c : AuxNs4263 W f) (N : Finset (AuxNs364 L W)) (hN : ∀ b ∈ N, b.1 ∈ aux_decl_481 W f) (y : aux_sym_2850 c)
    (b : ↥N) : linearMapFinsetDef_3 c N hN y b = b.1.2.ev ((y ⟨b.1.1, hN _ b.2⟩ : b.1.1.auxDef_206) / b.1.1.aux_sym_27 (c.t (b.1.aux_decl_367 f))) :=
  rfl

variable [CharZero (ResidueField W)]

theorem aux_sym_3901 (aux_sym_5952 : AuxNs1114) (c : AuxNs4263 W f) (N : Finset (AuxNs364 L W)) (hN : ∀ b ∈ N, b.1 ∈ aux_decl_481 W f)
    (V : AuxNs5 L W) (hV : V ∈ aux_decl_481 W f)
    (hd : 2 * V.g - 1 + ((N.filter fun b => b.1 = V).card : ℤ) ≤ (c.E V).degree)
    (v : ↥N → ResidueField W) (aux_sym_6589 : ∀ b : ↥N, b.1.1 ≠ V → v b = 0) :
    v ∈ LinearMap.range (linearMapFinsetDef_3 c N hN) := by
  let aux_sym_2654 : Finset (aux_sym_360 (ResidueField W) V.auxDef_206) := N.preimage (fun P => (⟨V, P⟩ : AuxNs364 L W))
    (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have h_step_44478 : ∀ P, P ∈ aux_sym_2654 ↔ (⟨V, P⟩ : AuxNs364 L W) ∈ N := fun P => Finset.mem_preimage
  let a : aux_sym_360 (ResidueField W) V.auxDef_206 → ResidueField W := fun P =>
    if hP : P ∈ aux_sym_2654 then v ⟨⟨V, P⟩, (h_step_44478 P).1 hP⟩ else 0
  let tt : aux_sym_360 (ResidueField W) V.auxDef_206 → V.auxDef_206 := fun P => V.aux_sym_27 (c.t (AuxNs364.aux_decl_367 ⟨V, P⟩ f))
  let α : aux_sym_360 (ResidueField W) V.auxDef_206 → V.auxDef_206 := fun P => if P ∈ aux_sym_2654 then algebraMap _ _ (a P) * tt P else 0
  let E' : aux_sym_4569 (ResidueField W) V.auxDef_206 := c.E V - ∑ P ∈ aux_sym_2654, aux_sym_283 P
  have aux_sym_2202 : ∀ P ∈ aux_sym_2654, c.E V P - 1 ≥ E' P := by
    intro P hP
    have : (aux_sym_283 P) P ≤ (∑ P' ∈ aux_sym_2654, aux_sym_283 P') P := by
      rw [Finsupp.finsetSum_apply]
      exact Finset.single_le_sum (f := fun P' => (aux_sym_283 P') P)
        (fun P' _ => Finsupp.single_nonneg.2 zero_le_one P) hP
    rw [Finsupp.single_eq_same] at this
    simp only [E', Finsupp.sub_apply]
    omega
  have h_step_50394 : E' ≤ c.E V := sub_le_self _ (Finset.sum_nonneg fun P _ => Finsupp.single_nonneg.2 zero_le_one)
  have hcard : aux_sym_2654.card ≤ (N.filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn (fun P => (⟨V, P⟩ : AuxNs364 L W))
      (fun P hP => Finset.mem_filter.2 ⟨(h_step_44478 P).1 hP, rfl⟩) (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have aux_sym_8921 : 2 * (aux_sym_2928 (ResidueField W) V.auxDef_206 : ℤ) - 1 ≤ E'.degree := by
    simp only [E', map_sub, map_sum, Finsupp.degree_single, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : V.g = aux_sym_2928 (ResidueField W) V.auxDef_206 := rfl
    omega
  have aux_sym_9449 : ∀ P, tt P ≠ 0 := fun P => V.aux_iff_lem_786.2 (c.unit ⟨V, P⟩ hV)
  have aux_sym_446 : ∀ P, c.E V P = -P.aux_sym_61 (tt P) := fun P => c.closed ⟨V, P⟩ hV
  have hα : α ∈ aux_sym_7833 (c.E V) := by
    intro P
    by_cases hP : P ∈ aux_sym_2654
    · simp only [α, hP, ite_true]
      rw [aux_sym_446 P, aux_sym_360.aux_sym_61, neg_neg, WithZero.exp_log ((map_ne_zero _).2 (aux_sym_9449 P)), map_mul]
      exact mul_le_of_le_one_left' (alg_hom_le_lem_19 P _)
    · simp only [α, hP, ite_false, map_zero]
      exact zero_le
  obtain ⟨x, hx, hxE⟩ := (aux_sym_5952 (ResidueField W) V.auxDef_206).2 (c.E V) E' h_step_50394 aux_sym_8921 α hα
  refine ⟨Pi.single ⟨V, hV⟩ ⟨x, hx⟩, funext ?_⟩
  rintro ⟨aux_sym_3389, hb⟩
  rw [eq_of_finset_lem_63]
  by_cases e : aux_sym_3389.1 = V
  · obtain ⟨P, rfl⟩ := aux_eq_lem_5087 aux_sym_3389 e
    have hP : P ∈ aux_sym_2654 := (h_step_44478 P).2 hb
    change P.ev (((Pi.single (M := fun V : ↥(aux_decl_481 W f) => ↥(aux_sym_2217 (c.E V.1))) ⟨V, hV⟩ ⟨x, hx⟩ ⟨V, hV⟩ :
      ↥(aux_sym_2217 (c.E V))) : V.auxDef_206) / tt P) = v ⟨⟨V, P⟩, hb⟩
    rw [Pi.single_eq_same]
    change P.ev (x / tt P) = v ⟨⟨V, P⟩, hb⟩
    have hva : a P = v ⟨⟨V, P⟩, hb⟩ := dite_eq_left hP
    rw [← hva]
    apply aux_sym_360.aux_sym_4299
    have h1 : P.1 (α P - x) ≤ WithZero.exp (E' P) := hxE P
    simp only [α, hP, ite_true] at h1
    set z := algebraMap (ResidueField W) V.auxDef_206 (a P) * tt P - x with hz
    have e2 : x / tt P - algebraMap (ResidueField W) V.auxDef_206 (a P) = -(z / tt P) := by
      rw [hz]
      field_simp [aux_sym_9449 P]
      ring
    rw [e2, Valuation.map_neg]
    by_cases z0 : z = 0
    · rw [z0, zero_div, map_zero]
      exact zero_lt_one
    · rw [P.aux_eq_lem_12141 z0, WithZero.exp_le_exp] at h1
      have h2 := aux_sym_2202 P hP
      rw [aux_sym_446 P] at h2
      rw [← aux_sym_360.aux_lem_281 _ (div_ne_zero z0 (aux_sym_9449 P)), div_eq_mul_inv, aux_sym_360.aux_lem_136 _ z0 (inv_ne_zero (aux_sym_9449 P)),
        ← zpow_neg_one, aux_sym_360.aux_eq_lem_11419]
      linarith
  · rw [aux_sym_6589 ⟨aux_sym_3389, hb⟩ e, Pi.single_eq_of_ne (fun h => e (congrArg Subtype.val h))]
    simp only [ZeroMemClass.coe_zero, zero_div]
    exact aux_lem_19101 _

theorem aux_lem_9575 (aux_sym_5952 : AuxNs1114) (c : AuxNs4263 W f) (N : Finset (AuxNs364 L W)) (hN : ∀ b ∈ N, b.1 ∈ aux_decl_481 W f)
    [Fintype ↥(aux_decl_481 W f)] (G : Set (AuxNs5 L W))
    (hG : ∀ V ∈ aux_decl_481 W f, V ∈ G → 2 * V.g - 1 + ((N.filter fun b => b.1 = V).card : ℤ) ≤ (c.E V).degree)
    (v : ↥N → ResidueField W) (aux_sym_6589 : ∀ b : ↥N, b.1.1 ∉ G → v b = 0) :
    v ∈ LinearMap.range (linearMapFinsetDef_3 c N hN) := by
  have e : v = ∑ V : ↥(aux_decl_481 W f), fun b : ↥N => if b.1.1 = V.1 then v b else 0 := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single (⟨b.1.1, hN _ b.2⟩ : ↥(aux_decl_481 W f))]
    · simp
    · intro V _ aux_sym_8036
      have : ¬ b.1.1 = V.1 := fun e => aux_sym_8036 (Subtype.ext e.symm)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e]
  refine Submodule.sum_mem _ fun V _ => ?_
  by_cases h_step_2677 : V.1 ∈ G
  · exact aux_sym_3901 aux_sym_5952 c N hN V.1 V.2 (hG _ V.2 h_step_2677) _ (fun b hb => by simp [hb])
  · have : (fun b : ↥N => if b.1.1 = V.1 then v b else 0) = 0 := by
      funext b
      split_ifs with hb
      · exact aux_sym_6589 b (hb ▸ h_step_2677)
      · rfl
    rw [this]
    exact Submodule.zero_mem _

end aux_sym_5167.AuxNs99.AuxNs1342
