module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly58
public import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe5

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial IntermediateField AuxNs3019.AuxNs6255 aux_sym_5167.V

namespace AuxNs2991

section Val
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

theorem aux_lem_9595 {g : K} (h : g ∈ z.A) : z.val g = z.φ ⟨g, h⟩ := by
  simp only [AuxStruct13.val, h, ↓reduceDIte]

theorem aux_sym_290 : z.val 0 = 0 := by
  rw [aux_lem_9595 z (zero_mem _)]
  exact map_zero z.φ

theorem aux_lem_319 : z.val 1 = 1 := by
  rw [aux_lem_9595 z (one_mem _)]
  exact map_one z.φ

theorem aux_eq_lem_4 (n : ℕ) : z.val (n : K) = n := by
  rw [aux_lem_9595 z (natCast_mem _ n)]
  exact map_natCast z.φ n

theorem aux_lem_530 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [aux_lem_9595 z (add_mem ha hb), aux_lem_9595 z ha, aux_lem_9595 z hb]
  exact map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩

theorem aux_lem_585 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [aux_lem_9595 z (mul_mem ha hb), aux_lem_9595 z ha, aux_lem_9595 z hb]
  exact map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩

theorem aux_lem_531 {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  rw [aux_lem_9595 z (pow_mem ha n), aux_lem_9595 z ha]
  exact map_pow z.φ ⟨a, ha⟩ n

theorem aux_lem_253 {g : K} (hg : g ∈ z.A) (hi : g⁻¹ ∈ z.A) (h0 : g ≠ 0) : z.val g ≠ 0 := by
  intro h
  have := aux_lem_585 z hg hi
  rw [mul_inv_cancel₀ h0, aux_lem_319, h, zero_mul] at this
  exact one_ne_zero this

theorem aux_lem_80 {S : Subsemiring K} {x : K} (hx : x ∈ S) (p : K[X]) (hp : ∀ i, p.coeff i ∈ S) : p.eval x ∈ S := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hp i) (pow_mem hx i)

end Val

section auxDef_3405
variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] (D : Derivation k K K)
  (D' : Derivation ℤ F F) (z : AuxStruct13 K F) (s : F)

def aux_sym_3781 (g : K) : F := D' (z.val g) - z.val (D g) * s

def derivationDef_83 : Subsemiring K where
  carrier := {g | g ∈ z.A ∧ D g ∈ z.A}
  zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩
  one_mem' := ⟨one_mem _, by rw [Derivation.map_one_eq_zero]; exact zero_mem _⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩

variable {D D' z s}

theorem aux_lem_13889 : aux_sym_3781 D D' z s 0 = 0 := by
  simp only [aux_sym_3781, map_zero, aux_sym_290, zero_mul, sub_zero]

theorem aux_lem_3819 : aux_sym_3781 D D' z s 1 = 0 := by
  simp only [aux_sym_3781, Derivation.map_one_eq_zero, aux_lem_319, aux_sym_290, zero_mul, sub_zero]

theorem aux_eq_lem_9397 {a b : K} (ha : a ∈ derivationDef_83 D z) (hb : b ∈ derivationDef_83 D z) :
    aux_sym_3781 D D' z s (a + b) = aux_sym_3781 D D' z s a + aux_sym_3781 D D' z s b := by
  simp only [aux_sym_3781]
  rw [aux_lem_530 z ha.1 hb.1, map_add, map_add, aux_lem_530 z ha.2 hb.2]
  ring

theorem aux_lem_20300 {a b : K} (ha : a ∈ derivationDef_83 D z) (hb : b ∈ derivationDef_83 D z) :
    aux_sym_3781 D D' z s (a * b) = z.val a * aux_sym_3781 D D' z s b + z.val b * aux_sym_3781 D D' z s a := by
  simp only [aux_sym_3781]
  rw [aux_lem_585 z ha.1 hb.1]
  simp only [Derivation.leibniz, smul_eq_mul]
  rw [aux_lem_530 z (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2), aux_lem_585 z ha.1 hb.2, aux_lem_585 z hb.1 ha.2]
  ring

variable (D D' z s) in
def flat : Subsemiring K where
  carrier := {g | g ∈ derivationDef_83 D z ∧ aux_sym_3781 D D' z s g = 0}
  zero_mem' := ⟨zero_mem _, aux_lem_13889⟩
  one_mem' := ⟨one_mem _, aux_lem_3819⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by rw [aux_eq_lem_9397 ha.1 hb.1, ha.2, hb.2, add_zero]⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [aux_lem_20300 ha.1 hb.1, ha.2, hb.2, mul_zero, mul_zero, add_zero]⟩

theorem aux_lem_19647 {y : K} (hy : y ∈ derivationDef_83 D z) (n : ℕ) :
    aux_sym_3781 D D' z s (y ^ (n + 1)) = (n + 1) * z.val y ^ n * aux_sym_3781 D D' z s y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, aux_lem_20300 (pow_mem hy _) hy, ih, aux_lem_531 z hy.1]
    push_cast
    ring

theorem eval_eq_of_poly_coeff_lem_4 {y : K} (hy : y ∈ derivationDef_83 D z) (p : K[X]) (hp : ∀ i, p.coeff i ∈ flat D D' z s) :
    p.eval y ∈ derivationDef_83 D z ∧ (derivative p).eval y ∈ z.A ∧
      aux_sym_3781 D D' z s (p.eval y) = z.val ((derivative p).eval y) * aux_sym_3781 D D' z s y := by
  rw [p.as_sum_support_C_mul_X_pow]
  refine Finset.sum_induction _ (fun q : K[X] => q.eval y ∈ derivationDef_83 D z ∧ (derivative q).eval y ∈ z.A ∧
      aux_sym_3781 D D' z s (q.eval y) = z.val ((derivative q).eval y) * aux_sym_3781 D D' z s y) ?_ ?_ ?_
  · rintro q r ⟨hq, hq', h_step_8192⟩ ⟨hr, hr', hrd⟩
    simp only [eval_add, derivative_add]
    refine ⟨add_mem hq hr, add_mem hq' hr', ?_⟩
    rw [aux_eq_lem_9397 hq hr, h_step_8192, hrd, aux_lem_530 z hq' hr', add_mul]
  · refine ⟨by rw [eval_zero]; exact zero_mem _, by rw [derivative_zero, eval_zero]; exact zero_mem _, ?_⟩
    rw [eval_zero, derivative_zero, eval_zero, aux_lem_13889, aux_sym_290, zero_mul]
  · intro i _
    have ha := hp i
    simp only [eval_mul, eval_C, eval_pow, eval_X, derivative_C_mul_X_pow]
    refine ⟨mul_mem ha.1 (pow_mem hy i), mul_mem (mul_mem ha.1.1 (natCast_mem _ i)) (pow_mem hy.1 _), ?_⟩
    rw [aux_lem_20300 ha.1 (pow_mem hy i), ha.2, mul_zero, add_zero]
    cases i with
    | zero => simp [aux_lem_3819, aux_sym_290]
    | succ m =>
      rw [aux_lem_19647 hy m, aux_lem_585 z (mul_mem ha.1.1 (natCast_mem _ _)) (pow_mem hy.1 _),
        aux_lem_585 z ha.1.1 (natCast_mem _ _), aux_eq_lem_4, aux_lem_531 z hy.1, Nat.add_sub_cancel]
      push_cast
      ring

end auxDef_3405

section Model
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def aux_sym_636 (t y : K) : k[X][X] →+* K := eval₂RingHom (aeval t).toRingHom y

theorem aux_eq_lem_16572 (t y : K) (P : k[X][X]) : aux_sym_636 t y P = (P.map (aeval t).toRingHom).eval y := by
  rw [eval_map]
  rfl

theorem ne_zero_of_poly_lem_13 [CharZero k] {G : k[X][X]} {t y : K} (hM : AuxNs3019.AuxNs6255.AuxNs6188 G t y) :
    aux_sym_636 t y (derivative G) ≠ 0 := by
  have key : ∀ P : k[X][X], aeval y (P.map (aeval (AdjoinSimple.gen k t)).toRingHom) = aux_sym_636 t y P := by
    intro P
    rw [aeval_def, eval₂_map]
    exact congrArg (fun f => P.eval₂ f y) (RingHom.ext fun p => AuxNs2361.alg_hom_aeval_eq_of_poly_lem_6 t p)
  have h := (AuxNs2361.aeval_of_poly_lem hM).aeval_derivative_ne_zero (x := y) (by rw [key]; exact hM.root)
  rwa [derivative_map, key] at h

def aux_sym_394 (t y : K) : IntermediateField k K where
  carrier := {g | ∃ P Q : k[X][X], aux_sym_636 t y Q ≠ 0 ∧ g = aux_sym_636 t y P / aux_sym_636 t y Q}
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    exact ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [div_add_div _ _ hQ hQ', map_add, map_mul, map_mul, map_mul]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  algebraMap_mem' c := ⟨C (C c), 1, by simp, by simp [aux_sym_636]⟩
  inv_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    by_cases hP : aux_sym_636 t y P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, inv_div _ _⟩

theorem aux_lem_5079 {G : k[X][X]} {t y : K} (hM : AuxNs3019.AuxNs6255.AuxNs6188 G t y) (g : K) :
    ∃ P Q : k[X][X], aux_sym_636 t y Q ≠ 0 ∧ g = aux_sym_636 t y P / aux_sym_636 t y Q := by
  have hle : k⟮t, y⟯ ≤ aux_sym_394 t y := by
    rw [adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact ⟨C X, 1, by simp, by simp [aux_sym_636]⟩
    · exact ⟨X, 1, by simp, by simp [aux_sym_636]⟩
  have hg : g ∈ k⟮t, y⟯ := by
    rw [hM.adjoin_eq]
    trivial
  exact hle hg

open Classical in
def coeffDef_19 (P : k[X][X]) : Finset k := P.support.biUnion fun i => (P.coeff i).coeffs

open Classical in
theorem coeff_mem_of_poly_lem_11 (P : k[X][X]) (i j : ℕ) (h : (P.coeff i).coeff j ≠ 0) :
    (P.coeff i).coeff j ∈ coeffDef_19 P := by
  refine Finset.mem_biUnion.mpr ⟨i, ?_, coeff_mem_coeffs h⟩
  rw [mem_support_iff]
  rintro h0
  rw [h0, coeff_zero] at h
  exact h rfl

end Model

end AuxNs2991

open AuxNs2991 in
theorem aux_lem_25678 : AuxNs2991 := by
  intro hP k K _ _ _ _ G t y D hM Γ
  classical
  choose P Q hQ hPQ using aux_lem_5079 hM
  obtain ⟨Γ', h_step_55945⟩ : ∃ Γ' : Finset K, Γ' = ({t, y, D y, (aux_sym_636 t y (derivative G))⁻¹} : Finset K) ∪ Γ ∪
      Γ.image (fun g => (aux_sym_636 t y (Q g))⁻¹) ∪ Γ.image (fun g => D (aux_sym_636 t y (Q g))⁻¹) := ⟨_, rfl⟩
  obtain ⟨h_step_40567, h_step_5971⟩ : ∃ h_step_40567 : Finset k, h_step_40567 = coeffDef_19 G ∪ Γ.biUnion (fun g => coeffDef_19 (P g) ∪ coeffDef_19 (Q g)) :=
    ⟨_, rfl⟩
  obtain ⟨Γ₀, B, hsub, hB, hBc, aux_sym_5024⟩ := hP k K G t y hM Γ' h_step_40567
  refine ⟨Γ₀, B, hB, hBc, fun F _ z₀ hz₀ t' y' hG hBt => ?_⟩
  obtain ⟨z, hz, aux_sym_3171, ht, hy⟩ := aux_sym_5024 F z₀ hz₀ t' y' hG hBt
  have hA : ∀ x ∈ Γ', x ∈ z.A := hz.1
  have h_step_35130 : ∀ x ∈ ({t, y, D y, (aux_sym_636 t y (derivative G))⁻¹} : Finset K), x ∈ z.A := fun x hx =>
    hA x (by rw [h_step_55945]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  have h_step_40426 : ∀ g ∈ Γ, g ∈ z.A := fun g hg =>
    hA g (by rw [h_step_55945]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hg)))
  refine ⟨z, ⟨h_step_40426, hz.2⟩, aux_sym_3171, ht, hy, fun D' h_step_21322 hD' g hg => ?_⟩
  have hconst : ∀ c ∈ h_step_40567, algebraMap k K c ∈ flat D D' z (D' t') := by
    intro c hc
    obtain ⟨h_step_54585, h_step_8070⟩ := aux_sym_3171 c (hz₀.1 c (hsub hc))
    refine ⟨⟨h_step_54585, by rw [Derivation.map_algebraMap]; exact zero_mem _⟩, ?_⟩
    simp only [aux_sym_3781, Derivation.map_algebraMap, aux_sym_290, zero_mul, sub_zero, h_step_8070, hD']
  have hcoeff : ∀ R : k[X][X], coeffDef_19 R ⊆ h_step_40567 → ∀ i j,
      algebraMap k K ((R.coeff i).coeff j) ∈ flat D D' z (D' t') := by
    intro R hR i j
    by_cases h0 : (R.coeff i).coeff j = 0
    · rw [h0, map_zero]
      exact zero_mem _
    · exact hconst _ (hR (coeff_mem_of_poly_lem_11 R i j h0))
  have htf : t ∈ flat D D' z (D' t') := by
    refine ⟨⟨h_step_35130 t (by simp), by rw [h_step_21322]; exact one_mem _⟩, ?_⟩
    simp only [aux_sym_3781, h_step_21322, aux_lem_319, one_mul, ht, sub_self]
  have hcf : ∀ R : k[X][X], coeffDef_19 R ⊆ h_step_40567 → ∀ i, aeval t (R.coeff i) ∈ flat D D' z (D' t') := by
    intro R hR i
    rw [aeval_def, ← eval_map]
    exact aux_lem_80 htf _ fun j => by rw [coeff_map]; exact hcoeff R hR i j
  have h_step_32086 : coeffDef_19 G ⊆ h_step_40567 := by
    rw [h_step_5971]
    exact Finset.subset_union_left
  have hyw : y ∈ derivationDef_83 D z := ⟨h_step_35130 y (by simp), h_step_35130 (D y) (by simp)⟩
  obtain ⟨-, h_step_43943, h_step_45035⟩ := eval_eq_of_poly_coeff_lem_4 hyw (G.map (aeval t).toRingHom)
    (fun i => by rw [coeff_map]; exact hcf G h_step_32086 i)
  rw [derivative_map, ← aux_eq_lem_16572] at h_step_43943 h_step_45035
  rw [← aux_eq_lem_16572, show aux_sym_636 t y G = 0 from hM.root, aux_lem_13889] at h_step_45035
  have aux_sym_8036 := aux_lem_253 z h_step_43943 (h_step_35130 _ (by simp)) (ne_zero_of_poly_lem_13 hM)
  have hyf : y ∈ flat D D' z (D' t') := ⟨hyw, (mul_eq_zero.mp h_step_45035.symm).resolve_left aux_sym_8036⟩
  have aux_sym_1515 : ∀ R : k[X][X], coeffDef_19 R ⊆ h_step_40567 → aux_sym_636 t y R ∈ flat D D' z (D' t') := by
    intro R hR
    rw [aux_eq_lem_16572]
    exact aux_lem_80 hyf _ fun i => by rw [coeff_map]; exact hcf R hR i
  have hPc : coeffDef_19 (P g) ⊆ h_step_40567 := fun c hc => by
    rw [h_step_5971]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_union_left _ hc⟩)
  have aux_sym_9943 : coeffDef_19 (Q g) ⊆ h_step_40567 := fun c hc => by
    rw [h_step_5971]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_union_right _ hc⟩)
  have hQf := aux_sym_1515 _ aux_sym_9943
  have hinv : (aux_sym_636 t y (Q g))⁻¹ ∈ derivationDef_83 D z := by
    refine ⟨hA _ ?_, hA _ ?_⟩ <;> rw [h_step_55945]
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)
  have h_step_10356 := aux_lem_20300 (D' := D') (s := D' t') hQf.1 hinv
  rw [mul_inv_cancel₀ (hQ g), aux_lem_3819, hQf.2, mul_zero, add_zero] at h_step_10356
  have h_step_42635 : (aux_sym_636 t y (Q g))⁻¹ ∈ flat D D' z (D' t') :=
    ⟨hinv, (mul_eq_zero.mp h_step_10356.symm).resolve_left (aux_lem_253 z hQf.1.1 hinv.1 (hQ g))⟩
  have hgf : g ∈ flat D D' z (D' t') := by
    rw [hPQ g, div_eq_mul_inv]
    exact mul_mem (aux_sym_1515 _ hPc) h_step_42635
  exact sub_eq_zero.mp hgf.2

end aux_sym_5167.aux_sym_9420
