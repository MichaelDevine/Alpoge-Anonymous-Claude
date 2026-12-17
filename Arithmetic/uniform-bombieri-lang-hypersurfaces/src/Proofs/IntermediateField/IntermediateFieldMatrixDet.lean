import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs7
import Proofs.IntermediateField.IntermediateFieldValuationDerivation2
set_option autoImplicit false
noncomputable section
namespace AuxNs5267.aux_sym_2504.AuxNs2729
open Filter Submodule

variable {F K L σ : Type} [Field F] [Field K] [Field L] [Fintype σ] [DecidableEq σ] {W : ValuationSubring K} {a b : K} {p : ℕ} {i : σ}
def aux_sym_74 (W : ValuationSubring K) : W →+* aux_sym_5292 W := IsLocalRing.residue W
theorem aux_eq_lem_9865 (a : W) : aux_sym_4713 W a = aux_sym_74 W a := dif_pos a.2
theorem aux_eq_lem_8291 (h : a ∈ W) (k : b ∈ W) : aux_sym_4713 W (a * b) = aux_sym_4713 W a * aux_sym_4713 W b :=
  (aux_eq_lem_9865 (⟨a, h⟩ * ⟨b, k⟩)).trans ((map_mul ..).trans (congrArg₂ _ (aux_eq_lem_9865 _).symm (aux_eq_lem_9865 _).symm))
theorem aux_eq_lem_9732 (h : a ∈ W) (k : b ∈ W) : aux_sym_4713 W (a + b) = aux_sym_4713 W a + aux_sym_4713 W b :=
  (aux_eq_lem_9865 (⟨a, h⟩ + ⟨b, k⟩)).trans ((map_add ..).trans (congrArg₂ _ (aux_eq_lem_9865 _).symm (aux_eq_lem_9865 _).symm))
theorem aux_eq_lem_10324 (h : a ∈ W) (n : ℕ) : aux_sym_4713 W (a ^ n) = aux_sym_4713 W a ^ n :=
  (aux_eq_lem_9865 (⟨a, h⟩ ^ n)).trans ((map_pow ..).trans (congrArg (· ^ n) (aux_eq_lem_9865 _).symm))
theorem aux_lem_12473 : aux_sym_4713 W 0 = 0 := (aux_eq_lem_9865 0).trans (map_zero _)
theorem aux_ne_zero_lem_74 (n : a ≠ 0) (h : a ∈ W) (k : a⁻¹ ∈ W) : aux_sym_4713 W a ≠ 0 := left_ne_zero_of_mul_eq_one
  ((aux_eq_lem_8291 h k).symm.trans ((congrArg _ (mul_inv_cancel₀ n)).trans ((aux_eq_lem_9865 1).trans (map_one _))))
theorem det_eq_of_matrix_lem_46 {A : Matrix σ σ K} (h : ∀ i j, A i j ∈ W) : aux_sym_4713 W A.det = (Matrix.of fun i j => aux_sym_4713 W (A i j)).det := by
  have e : A.det = ((Matrix.of fun i j => (⟨_, h i j⟩ : W)).det : W) := (W.subtype.map_det (Matrix.of fun i j => ⟨_, h i j⟩)).symm
  rw [e, aux_eq_lem_9865, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i j => (aux_eq_lem_9865 ⟨_, h i j⟩).symm)
theorem aux_sym_5205 [CharZero K] [CharZero L] [Algebra K L] (V : ValuationSubring ℚ) (W : ValuationSubring K) (W' : ValuationSubring L) [o : aux_sym_9773 V W]
    [o' : aux_sym_9773 V W'] [h_step_39265 : aux_sym_9773 W W'] (c : aux_sym_5292 V) : ∃ q : ℚ, (q : K) ∈ W ∧ (q : L) ∈ W' ∧ (∀ x : aux_sym_5292 W', c • x = aux_sym_4713 W' q * x ∧ c • x = aux_sym_4713 W q • x) ∧
      ∀ u : σ → aux_sym_5292 W, (aux_sym_4713 W q, aux_sym_4713 W q) ∈ aux_sym_9184 u i := by
  obtain ⟨q, rfl⟩ : ∃ q, aux_sym_74 V q = c := IsLocalRing.residue_surjective c
  have e : o'.β (aux_sym_74 V q) = aux_sym_4713 W' q.1 := aux_eq_lem_9865 q ▸ o'.aux_sym_2756.2 q
  refine ⟨q, o.aux_sym_2756.1.ge q.2, o'.aux_sym_2756.1.ge q.2, fun x => ⟨congrArg (· * x) e, congrArg (· * x) (e.trans ?_)⟩, fun u => ?_⟩
  · rw [h_step_39265.aux_sym_2756.2, map_ratCast]
  · rw [show aux_sym_4713 W q.1 = o.β (aux_sym_74 V q) from aux_eq_lem_9865 q ▸ (o.aux_sym_2756.2 q).symm]
    exact aux_lem_28898 (W := V.toSubring) (o.β.comp (aux_sym_74 V)) q
theorem aux_sym_776 {z : σ → L} {C C' : L →+ L} (h : AuxNs720 p z C) (h' : AuxNs720 p z C') (g : L) : C g = C' g := by
  obtain ⟨a, rfl⟩ := h.gen g
  simp only [map_sum, h.lin, h'.lin, h.mon, h'.mon]
theorem aux_lem_14999 (aux_sym_646 : auxDef_9778) (aux_sym_7737 : auxDef_7244) (aux_sym_2728 : auxDef_9143) [Algebra F K] [Algebra F L] [CharP F p] [CharP K p] [PerfectField F] (hp : p.Prime)
    (β : K →+* L) {v : σ → K} {D D'} (f : aux_sym_2504 (k := F) (β ∘ v) D) (f' : aux_sym_2504 (k := F) v D') {z C} (c : AuxNs720 p z C) (n : aux_sym_211 D z ≠ 0) {h x : L} {y}
    (e : (traceRingHomDef β (h ^ p * aux_sym_211 D z * x), y) ∈ aux_sym_9184 v i) : ∃ y, (traceRingHomDef β (h * aux_sym_211 D z * C x), y) ∈ aux_sym_9184 v i := by
  obtain ⟨C₁, c₁⟩ := aux_sym_646 p F L σ _ D hp f
  obtain ⟨C₂, c₂⟩ := aux_sym_646 p F K σ _ D' hp f'
  obtain ⟨C₃, c₃, k⟩ := aux_sym_7737 p F L σ _ D hp f C₁ z c₁ n
  rw [aux_sym_776 c c₃, mul_assoc, mul_comm (aux_sym_211 D z), ← k, ← c₁.lin, (aux_sym_2728 p K L σ β v C₂ C₁ hp c₂ c₁).2, mul_comm x, ← mul_assoc]
  exact aux_decl_511 hp.pos c₂.lin c₂.mon e
variable {W : aux_sym_7879} (R : aux_sym_22 W) [aux_sym_7723 K] [aux_sym_7723 L] {v : σ → K}
include R
theorem eventually_mem_lem_6 (h : (a, b) ∈ aux_sym_9184 v i) : ∀ᶠ p in aux_sym_8188, a ∈ W K p ∧ b ∈ W K p ∧ (aux_sym_4713 (W K p) a, aux_sym_4713 (W K p) b) ∈ aux_sym_9184 (aux_sym_4713 (W K p) ∘ v) i := by
  obtain ⟨d, k⟩ := ring_hom_eq_lem_8 h
  filter_upwards [R.mem K a, R.mem K b, R.mem K d, eventually_all.2 fun j => R.mem K (v j)] with p x y z w
  refine ⟨x, y, ?_⟩
  rw [show aux_sym_4713 _ a = _ from aux_eq_lem_9865 ⟨a, x⟩, show aux_sym_4713 _ b = _ from aux_eq_lem_9865 ⟨b, y⟩, show aux_sym_4713 (W K p) ∘ v = aux_sym_74 _ ∘ fun j => ⟨v j, w j⟩ from
    funext fun j => aux_eq_lem_9865 ⟨_, w j⟩]
  exact k _ _ (W K p).subtype _ _ _ _ ⟨d, z⟩ Subtype.val_injective rfl rfl rfl rfl
theorem ring_hom_eventually_mem_lem [Algebra K L] {A : ValuationSubring K} (e : ∀ a ∈ A, ∃ b, (a, b) ∈ aux_sym_9184 v i) {m : Set L} {x : L} (h : x ∈ span A m) :
    ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W L p)], aux_sym_4713 (W L p) x ∈ span ((aux_sym_9184 (aux_sym_4713 (W K p) ∘ v) i).map (RingHom.fst _ _)) (aux_sym_4713 (W L p) '' m) := by
  induction h using span_induction with
  | mem x h => exact .of_forall fun p _ => subset_span ⟨x, h, rfl⟩
  | zero => exact .of_forall fun p _ => aux_lem_12473 (W := W L p) ▸ zero_mem _
  | add x y _ _ a b =>
    filter_upwards [a, b, R.mem L x, R.mem L y] with p a b c d _
    rw [aux_eq_lem_9732 c d]; exact add_mem a b
  | smul c x _ a =>
    obtain ⟨y, e⟩ := e c c.2
    filter_upwards [a, eventually_mem_lem_6 R e, R.mem L x] with p a b d o
    rw [show c • x = algebraMap K L c * x from Algebra.smul_def c.1 x, aux_eq_lem_8291 (W := W L p) (a := algebraMap K L c) (o.aux_sym_2756.1.ge b.1) d, ← o.aux_sym_2756.2]
    exact smul_mem _ (⟨_, _, b.2.2, rfl⟩ : (aux_sym_9184 (aux_sym_4713 (W K p) ∘ v) i).map (RingHom.fst _ _)) a
theorem eventually_eq_lem_48 (aux_sym_6199 : auxDef_10206) [aux_sym_7723 ℚ] {G H : Submodule ℚ L} (g : G.FG) (h : H.FG) (n : ℕ) : ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W ℚ p) (W L p)],
    aux_sym_2528 (W ℚ p) (W L p) (G ^ n * H) = aux_sym_2528 _ _ G ^ n * aux_sym_2528 _ _ H := by
  induction n with
  | zero => exact .of_forall fun p _ => by simp
  | succ n ih =>
    filter_upwards [ih, ((aux_sym_6199 W R ℚ L).2.2.2 _ _ g ((g.pow n).mul h)).1] with p a b _
    rw [pow_succ', mul_assoc, b.1, a, pow_succ', mul_assoc]
omit R [aux_sym_7723 K] in
theorem aux_sym_60 {u : σ → L} {D} (f : aux_sym_2504 (k := ℚ) u D) : ∃ (K : Type) (_ : Field K) (_ : aux_sym_7723 K) (_ : Algebra K L) (v : σ → K) (D' : _),
    FiniteDimensional K L ∧ algebraMap K L ∘ v = u ∧ Subfield.closure (Set.range v) = ⊤ ∧ aux_sym_2504 (k := ℚ) v D' := by
  obtain ⟨K, _, _, _, v, fin, rfl, top⟩ := aux_sym_363 u f.fin
  choose D' h using fun a => aux_sym_1508 top (D a) (f.dual a)
  refine ⟨K, _, ⟨(intermediate_field_of_subfield_lem top).1, fun a h => ?_⟩, _, v, D', fin, rfl, top, h, .of_comp (algebraMap K L).toRatAlgHom f.ind, (intermediate_field_of_subfield_lem top).2.1,
    (intermediate_field_of_subfield_lem top).2.2⟩
  obtain ⟨q, e⟩ := IntermediateField.mem_bot.1 (aux_sym_7723.reg _ (h.algHom (algebraMap K L).toRatAlgHom))
  exact IntermediateField.mem_bot.2 ⟨q, (algebraMap K L).injective ((map_ratCast _ q).trans e)⟩

omit R in
theorem val (aux_sym_6199 : auxDef_10206) (aux_sym_6815 : traceFinrankEventuallyDef) (aux_sym_646 : auxDef_9778) (aux_sym_7737 : auxDef_7244) (aux_sym_2728 : auxDef_9143) : auxDef_663 := by
  intro W R L σ _ _ _ _ z _ s G I H _ s0 fg aux_sym_10434 M O u i D w aux_sym_4243 aux_sym_1573 f aux_sym_3308 aux_sym_6643 hy g aux_sym_7426
  refine or_iff_not_imp_left.2 fun aux_sym_8494 => ?_
  have : aux_sym_7723 ℚ := ⟨⟨∅, eq_top_iff.2 fun x _ => IntermediateField.algebraMap_mem _ x⟩, fun a _ => IntermediateField.algebraMap_mem _ a⟩
  obtain ⟨K, _, _, _, v, D', fin, rfl, top, f'⟩ := aux_sym_60 f
  obtain ⟨A, h, n, m, κ, T, aux_sym_6025, aux_sym_9461, h_step_54949, hT, lt, n1, aux_sym_6544⟩ := pre f'.ind top O aux_sym_3308.1 aux_sym_3308.2.1 aux_sym_3308.2.2 I fg aux_sym_10434 aux_sym_4243 s0 aux_sym_6643 hy aux_sym_7426 (not_lt.1 aux_sym_8494)
  refine ⟨_, lt, ?_⟩
  obtain ⟨aux_sym_4872, rfl⟩ := id aux_sym_4243
  obtain ⟨aux_sym_987, rfl⟩ := id fg
  choose t ht using fun r => (fg.pow n).mul (aux_sym_10434 r)
  choose y hy using fun x : m => aux_sym_6025 _ (n1 x x.2).1
  have k := aux_sym_6199 W R ℚ L
  filter_upwards [aux_sym_1573, (aux_sym_6199 W R K L).1, (aux_sym_6199 W R ℚ K).1, k.2.2.1 _ aux_sym_4872.finite_toSet, k.2.2.1 _ aux_sym_987.finite_toSet,
    (eventually_all_finset I).2 fun r u => (k.2.2.1 _ (t r).finite_toSet).and ((eventually_eq_lem_48 R aux_sym_6199 fg (aux_sym_10434 r) n).and ((eventually_all_finset (t r)).2
      fun x a => (R.mem L x).and (ring_hom_eventually_mem_lem R aux_sym_6025 (aux_sym_6544 r u x (ht r ▸ subset_span a))))),
    (k.2.2.2 _ _ aux_sym_4243 aux_sym_4243).2 ((algebraMap K L).toRatAlgHom.toLinearMap ∘ₗ T), (aux_sym_6815 W R K L).1 fin, (aux_sym_6815 W R L L).2 σ _ D f,
    (aux_sym_6815 W R K K).2 σ v D' f', R.mem L h, R.mem L (aux_sym_211 D z), R.mem L (aux_sym_211 D z)⁻¹, eventually_all.2 fun j => R.mem L (z j), eventually_mem_lem_6 R h_step_54949,
    (eventually_all_finset aux_sym_4872).2 fun x a => (R.mem L x).and (eventually_mem_lem_6 R (hT x (subset_span a))),
    eventually_all.2 fun x : m => (R.mem L x).and ((eventually_mem_lem_6 R (hy x)).and ((eventually_all_finset aux_sym_987).2 fun γ a => (R.mem L γ).and
      (ring_hom_eventually_mem_lem R aux_sym_6025 ((n1 x x.2).2 γ (subset_span a))))), mem_inf_of_left (eventually_ge_atTop (s * n + I.sup id)),
    mem_inf_of_right (mem_principal_self _)] with p aux_sym_1573 ⟨⟨o⟩, _, _⟩ ⟨⟨_⟩, _, _⟩ bM bG aux_sym_5289 aux_sym_4565 tr fL aux_sym_4889 aux_sym_442 h_step_20234 h_step_42823 aux_sym_7331 h_step_54949 aux_sym_8077 em lp hp
  intro _ C c j r h_step_6184 aux_sym_9551 γ hγ
  obtain ⟨D₁, f₁, d₁⟩ := fL
  obtain ⟨D₂, f₂, -⟩ := aux_sym_4889
  have h_step_38518 : aux_sym_211 D₁ (aux_sym_4713 (W L p) ∘ z) = aux_sym_4713 _ (aux_sym_211 D z) := by
    refine .trans ?_ (det_eq_of_matrix_lem_46 fun a b => (d₁ a _ (aux_sym_7331 b)).1).symm
    exact congrArg Matrix.det (Matrix.ext fun a b => (d₁ a _ (aux_sym_7331 b)).2)
  rw [show aux_sym_4713 (W L p) ∘ algebraMap K L ∘ v = o.β ∘ aux_sym_4713 (W K p) ∘ v from funext fun j => (o.aux_sym_2756.2 _).symm] at f₁
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + n := by
    refine Nat.exists_eq_add_of_le' (Nat.le_of_mul_le_mul_left ?_ s0)
    have : r ≤ I.sup id := Finset.le_sup (f := id) h_step_6184
    have : s * n + I.sup id ≤ p := lp
    omega
  have sc := aux_sym_5205 (i := i) (W ℚ p) (W K p) (W L p)
  obtain ⟨y₁, b⟩ : ∃ y, (traceRingHomDef o.β (aux_sym_4713 _ h ^ p * aux_sym_211 D₁ (aux_sym_4713 (W L p) ∘ z) * γ), y) ∈ aux_sym_9184 (aux_sym_4713 (W K p) ∘ v) i := by
    rw [h_step_38518, show aux_sym_4713 (W L p) h ^ p = (aux_sym_4713 _ h ^ s) ^ j * aux_sym_4713 _ h ^ (s * n + r) by
      rw [← pow_mul, ← pow_add, ← add_assoc, ← mul_add, ← aux_sym_9551], mul_assoc (_ ^ j)]
    refine aux_sym_472 (k := aux_sym_5292 (W ℚ p)) _ (fun c => (sc c).elim fun q e => ⟨_, e.2.2.2 _, fun x => (e.2.2.1 x).2⟩) (t := aux_sym_4713 _ '' aux_sym_987)
      (t' := aux_sym_4713 _ '' t r) (m := aux_sym_4713 _ '' m) ?_ ?_ j ?_
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, aux_sym_7858, e2⟩ := em ⟨x, a⟩
      refine ⟨⟨_, (tr.2 x e1).2.symm ▸ aux_sym_7858.2.2⟩, ?_⟩
      rintro _ ⟨γ, b, rfl⟩
      rw [← aux_eq_lem_10324 aux_sym_442, ← aux_eq_lem_8291 (pow_mem aux_sym_442 s) (e2 γ b).1, ← aux_eq_lem_8291 (mul_mem (pow_mem aux_sym_442 s) (e2 γ b).1) e1]
      exact (e2 γ b).2
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, e2⟩ := (aux_sym_5289 r h_step_6184).2.2 x a
      rw [mul_right_comm, ← aux_eq_lem_10324 aux_sym_442, ← aux_eq_lem_8291 (pow_mem aux_sym_442 _) e1, ← aux_eq_lem_8291 (mul_mem (pow_mem aux_sym_442 _) e1) h_step_20234]
      exact e2
    · obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := aux_sym_5289 r h_step_6184
      rwa [← bG.1, ← aux_sym_8407.1, ht, aux_sym_6691, ← mul_assoc, ← pow_add]
  obtain ⟨y₂, b⟩ := aux_lem_14999 aux_sym_646 aux_sym_7737 aux_sym_2728 hp o.β f₁ f₂ c (h_step_38518 ▸ aux_ne_zero_lem_74 aux_sym_9461 h_step_20234 h_step_42823) b
  obtain ⟨x, aux_sym_8863, h_step_36816, -, e, d⟩ : ∃ x ∈ span ℚ (aux_sym_4872 : Set L), x ∈ W L p ∧ T x ∈ W K p ∧ aux_sym_4713 _ x = C γ ∧
      (aux_sym_4713 _ κ * Algebra.trace _ _ (aux_sym_4713 _ h * aux_sym_4713 _ (aux_sym_211 D z) * C γ), aux_sym_4713 _ (T x)) ∈ aux_sym_9184 (aux_sym_4713 (W K p) ∘ v) i := by
    refine span_induction (p := fun y _ => ∃ x ∈ span ℚ (aux_sym_4872 : Set L), x ∈ W L p ∧ T x ∈ W K p ∧ aux_sym_4713 _ x = y ∧
      (aux_sym_4713 _ κ * Algebra.trace _ _ (aux_sym_4713 _ h * aux_sym_4713 _ (aux_sym_211 D z) * y), aux_sym_4713 _ (T x)) ∈ aux_sym_9184 (aux_sym_4713 (W K p) ∘ v) i) ?_
      ⟨0, zero_mem _, zero_mem _, by simp, aux_lem_12473, by
        rw [mul_zero, map_zero, mul_zero, map_zero, aux_lem_12473]; exact zero_mem _⟩ ?_ ?_ (bM.1.le (subset_span (aux_sym_1573 C c _ r h_step_6184 aux_sym_9551 γ hγ)))
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, -, e2, aux_sym_7858⟩ := aux_sym_8077 x a
      have := tr.2 _ (mul_mem (mul_mem aux_sym_442 h_step_20234) e1)
      refine ⟨x, subset_span a, e1, e2, rfl, ?_⟩
      rwa [← aux_eq_lem_8291 aux_sym_442 h_step_20234, ← aux_eq_lem_8291 (mul_mem aux_sym_442 h_step_20234) e1, this.2, ← aux_eq_lem_8291 h_step_54949.1 this.1]
    · rintro _ _ - - ⟨x, a1, a2, a3, rfl, aux_sym_6438⟩ ⟨x', aux_sym_8407, aux_sym_6691, aux_sym_5404, rfl, aux_sym_9087⟩
      refine ⟨x + x', add_mem a1 aux_sym_8407, add_mem a2 aux_sym_6691, map_add T x x' ▸ add_mem a3 aux_sym_5404, aux_eq_lem_9732 a2 aux_sym_6691, ?_⟩
      rw [map_add, aux_eq_lem_9732 a3 aux_sym_5404, mul_add, map_add, mul_add]
      exact add_mem aux_sym_6438 aux_sym_9087
    · rintro c _ - ⟨x, a1, a2, a3, rfl, aux_sym_6438⟩
      obtain ⟨q, aux_sym_1323, aux_sym_1492, e, b⟩ := sc c
      refine ⟨q • x, smul_mem _ q a1, ?_⟩
      rw [map_smul, Rat.smul_def, Rat.smul_def, aux_eq_lem_8291 aux_sym_1492 a2, aux_eq_lem_8291 aux_sym_1323 a3, mul_smul_comm, (e (_ * _)).2, map_smul, smul_eq_mul, mul_left_comm]
      exact ⟨mul_mem aux_sym_1492 a2, mul_mem aux_sym_1323 a3, (e _).1.symm, mul_mem (b _) aux_sym_6438⟩
  rw [h_step_38518] at b
  obtain ⟨x', a1, a2, a3⟩ := (aux_sym_4565 x aux_sym_8863 h_step_36816).2 ((o.aux_sym_2756.2 _).symm.trans (by
    rw [aux_lem_361 f₂.ind d (mul_mem h_step_54949.2.2 b), aux_lem_12473, zero_mul, map_zero]))
  exact ⟨x', ⟨a1, (map_eq_zero (algebraMap K L)).1 a2⟩, a3.trans e⟩

end AuxNs5267.aux_sym_2504.AuxNs2729
theorem AuxNs5267.aux_sym_2504.val (aux_sym_6199 : auxDef_10206) (aux_sym_6815 : traceFinrankEventuallyDef) (aux_sym_646 : auxDef_9778) (aux_sym_7737 : auxDef_7244) (aux_sym_2728 : auxDef_9143) : auxDef_663 := AuxNs2729.val aux_sym_6199 aux_sym_6815 aux_sym_646 aux_sym_7737 aux_sym_2728
