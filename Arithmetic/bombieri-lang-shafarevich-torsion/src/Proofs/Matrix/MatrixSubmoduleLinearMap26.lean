import Proofs.Matrix.MatrixSubmoduleSubgroup3
import Proofs.Matrix.MatrixLinearMapComplexDefs
import Proofs.NumberField.NumberFieldPolyMatrixNeZero3

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 aux_sym_1701 Matrix

def complexDef_442 {E : Type} [AddCommGroup E] {S : Set (E → ℂ)} (neg : ∀ F ∈ S, (fun a => F (-a)) ∈ S) (M : AddSubgroup E) :
    AddSubgroup E where
  carrier := {y | ∀ F ∈ S, ∀ x, (∀ m ∈ M, F (x + m) = 0) → F (x + y) = 0}
  zero_mem' _ _ _ h := h 0 M.zero_mem
  add_mem' {y y'} hy hy' F hF x h := by
    rw [← add_assoc]
    refine hy' F hF _ fun m hm => ?_
    rw [add_right_comm]
    exact hy F hF _ fun m' hm' => (add_assoc x m m').symm ▸ h _ (M.add_mem hm hm')
  neg_mem' {y} hy F hF x h := by
    simpa [add_comm] using hy _ (neg F hF) (-x) fun m hm => by simpa [add_comm] using h _ (M.neg_mem hm)

variable {g k q r N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F F' G : V (Fin g) → ℂ}

theorem AuxNs6166.aux_sym_226 (h : AuxNs6166 N Ω (r ^ 2) F) (r₀ : r ≠ 0) :
    AuxNs6166 (r * N) Ω 1 fun a => F ((r : ℝ)⁻¹ • a) := by
  have r₁ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  obtain ⟨f, f₁, f₂⟩ := h.aux_sym_5811
  refine ⟨⟨fun z => f ((r : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [f₂, complex_eq_lem_304, Prod.smul_fst, complex_eq_lem_32, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · rw [← congrFun (h.period l) _]
    simp only [aux_sym_79, smul_add, aux_eq_lem_6377, aux_eq_lem_9227, smul_smul, Nat.cast_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)]
    push_cast
    congr 2
    field_simp

theorem AuxNs6166.aux_lem_10839 (h : aux_sym_4990 Ω) (hF : AuxNs6166 N Ω q F) (hG : AuxNs6166 N Ω q G) (x : V (Fin g)) :
    AuxNs6166 N Ω (q + q) fun a => F (x + a) * G (-x + a) := by
  have zero {F} (hF : aux_sym_8435 Ω q F) : AuxNs6166 0 Ω q F := ⟨hF, fun l => funext fun a => by simp [aux_sym_79, sym, ex]⟩
  refine ⟨?_, fun l => funext fun a => ?_⟩
  · convert ((zero (hF.aux_sym_5811.aux_sym_79 h x)).mul (zero (hG.aux_sym_5811.aux_sym_79 h (-x)))).aux_sym_5811 using 2 with a
    simp only [Pi.mul_apply, aux_sym_79, add_comm a]
    rw [mul_mul_mul_comm, ← aux_lem_32162, aux_eq_lem_16444]
    simp [aux_eq_lem_5043]
  · rw [← congrFun (hF.period l) _, ← congrFun (hG.period l) _]
    simp only [aux_sym_79, add_assoc]
    rw [mul_mul_mul_comm, ← aux_lem_32162, aux_eq_lem_11325, aux_eq_lem_11325, aux_eq_lem_2536 _ (-x), aux_eq_lem_16444, aux_eq_lem_2536 x]
    push_cast
    congr 2
    ring

theorem AuxNs6166.aux_lem_28127 (h : aux_sym_4990 Ω) (hN : Even N) (N₀ : N ≠ 0) (hF : AuxNs6166 N Ω 1 F) (x y : V (Fin g)) :
    ∃ u : V (Fin g) → ℂ, u y ≠ 0 ∧ AuxNs6166 (2 * N) Ω 1 fun a => F (x + (2 : ℝ)⁻¹ • a) * u a := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 h hN N₀ (-x + (2 : ℝ)⁻¹ • y))
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 h hN N₀ ((2 : ℝ)⁻¹ • y))
  refine ⟨fun a => aux_sym_296 N Ω (-x + (2 : ℝ)⁻¹ • a) b * aux_sym_296 N Ω ((2 : ℝ)⁻¹ • a) c ^ 2,
    mul_ne_zero hb (pow_ne_zero 2 hc), ?_⟩
  simpa [mul_assoc] using AuxNs6166.aux_sym_226 (r := 2)
    ((hF.aux_lem_10839 h (aux_lem_24613 h hN b) x).mul ((aux_lem_24613 h hN c).pow 2)) two_ne_zero

def linearMapDef_43 : aux_sym_9092 (Fin g) →ₗ[ℚ] V (Fin g) where
  toFun := aux_sym_152
  map_add' a b := by ext <;> simp [aux_sym_152]
  map_smul' t a := by ext <;> simp [aux_sym_152, Rat.smul_def]

theorem aux_lem_6292 {e : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ l, IsRat (e (aux_sym_5846 l))) :
    ∃ p : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g), ∀ a, aux_sym_152 (p a) = e (aux_sym_152 a) := by
  have key (a) : (e.restrictScalars ℚ ∘ₗ linearMapDef_43) a ∈ LinearMap.range linearMapDef_43 := by
    obtain ⟨m, m₀, hm⟩ := AuxNs4764.aux_lem_29426 a
    obtain ⟨l, hl⟩ := AuxNs4764.aux_iff_lem_1106.1 hm
    obtain ⟨b, hb⟩ := AuxNs4764.aux_eq_lem_13947 (h l)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 m₀ : (m : ℚ) ≠ 0), ← map_smul, Nat.cast_smul_eq_nsmul]
    exact ⟨b, hb.trans (congrArg e hl.symm)⟩
  exact ⟨(LinearEquiv.ofInjective linearMapDef_43 AuxNs4764.aux_injective_lem_41).symm.toLinearMap ∘ₗ LinearMap.codRestrict _ _ key,
    fun a => LinearEquiv.ofInjective_symm_apply (f := linearMapDef_43) (h := AuxNs4764.aux_injective_lem_41) _⟩

variable {L : AddSubgroup (aux_sym_9092 (Fin g))}

theorem AuxNs3529.aux_lem_407 (h : AuxNs3529 Ω L q F) : AuxNs3529 Ω L q fun a => F (-a) := by
  obtain ⟨f, f₁, f₂⟩ := h.1
  refine ⟨⟨fun z => f (-z), f₁.comp differentiable_id.neg, fun a => ?_⟩, fun l hl => funext fun a => ?_⟩
  · simp only [f₂, aux_eq_lem_3862, Prod.fst_neg, aux_eq_lem_16229, neg_dotProduct, dotProduct_neg, neg_neg]
  · rw [← congrFun (h.2 _ (neg_mem hl)) _, show aux_sym_152 (-l) = -aux_sym_152 l from map_neg linearMapDef_43 l]
    simp only [aux_sym_79, neg_add, aux_eq_lem_16444, aux_eq_lem_2536 _ (-a), ← aux_eq_lem_2536]

namespace AuxNs3983

variable {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {σ : Γ} {a a' : aux_sym_9092 (Fin g)}

theorem aux_iff_lem_1831 (h' : AuxNs3529 X.Ω X.lattice q F') (c : AuxNs2310 σ.1 (X.action σ) F F')
    (e : X.action σ a = a') : F' (aux_sym_152 a') = 0 ↔ F (aux_sym_152 a) = 0 := by
  obtain ⟨n, n₀, hn⟩ := c a
  obtain ⟨b, hb⟩ := X.aux_lem_10226 σ n₀ a
  have hl : -b + a' ∈ X.lattice :=
    QuotientAddGroup.eq.1 (by simpa [AuxNs3684, e, eq_comm] using AuxNs3684.aux_sym_339 n₀ (one_dvd n) hb)
  rw [← σ.1.map_eq_zero_iff (x := F _), hn b hb, ← congrFun (h'.2 _ hl) (aux_sym_152 b), aux_sym_79, mul_eq_zero, or_iff_right (aux_ne_zero_lem_866 _),
    ← show aux_sym_152 _ = aux_sym_152 _ + aux_sym_152 _ from map_add linearMapDef_43 _ _, add_neg_cancel_left]

variable (X) in
def auxDef_14128 : AddSubgroup (aux_sym_9092 (Fin g)) where
  carrier := {a | (a : aux_sym_9092 (Fin g) ⧸ X.lattice) ∈ X.aux_decl_66}
  zero_mem' σ := map_zero (X.action σ)
  add_mem' ha hb σ := (map_add (X.action σ) _ _).trans (congrArg₂ _ (ha σ) (hb σ))
  neg_mem' ha σ := (map_neg (X.action σ) _).trans (congrArg _ (ha σ))

variable (X q) in
def auxDef_3188 : AddSubgroup (aux_sym_9092 (Fin g)) :=
  complexDef_442 (S := (· ∘ aux_sym_152) '' {F | AuxNs3529 X.Ω X.lattice q F})
    (fun _ ⟨F, h, e⟩ => ⟨_, h.aux_lem_407, funext fun a => e ▸ congrArg F (map_neg linearMapDef_43 a).symm⟩) X.auxDef_14128

variable (X q) in
noncomputable def auxDef_9748 : AddSubgroup (V (Fin g)) :=
  complexDef_442 (S := {F | AuxNs3529 X.Ω X.lattice q F}) (fun _ h => h.aux_lem_407)
    ((X.auxDef_3188 q).map linearMapDef_43.toAddMonoidHom)

theorem aux_iff_lem_576 : aux_sym_152 a ∈ X.auxDef_9748 q ↔ a ∈ X.auxDef_3188 q := by
  refine ⟨?_, fun h F _ x z => z _ ⟨a, h, rfl⟩⟩
  rintro h _ ⟨F, hF, rfl⟩ x z
  refine (congrArg F (map_add linearMapDef_43 x a)).trans (h F hF _ ?_)
  rintro _ ⟨m, hm, rfl⟩
  exact (congrArg F (map_add linearMapDef_43 x m)).symm.trans (hm _ ⟨F, hF, rfl⟩ x z)

theorem aux_mem_lem_2689 (r₀ : r ≠ 0) (hr : Even r) (h : a ∈ X.auxDef_3188 (r ^ 2)) (e : X.action σ a = a') :
    a' ∈ X.auxDef_3188 (r ^ 2) := by
  obtain ⟨ρ, c, -⟩ := X.complex_eq_lem_703 r₀ hr
  rintro _ ⟨F, hF, rfl⟩ x' z
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (X.action σ⁻¹ x')
  have key {b b' : aux_sym_9092 (Fin g)} (e : X.action σ⁻¹ b' = b) := aux_iff_lem_1831 (ρ σ⁻¹ ⟨F, hF⟩).2 (c σ⁻¹ ⟨F, hF⟩)
    (a := x' + b') (a' := x + b) (by rw [QuotientAddGroup.mk_add, map_add, ← hx, e, QuotientAddGroup.mk_add])
  refine (key ?_).1 (h _ ⟨_, (ρ σ⁻¹ ⟨F, hF⟩).2, rfl⟩ x fun m hm => (key (hm _)).2 (z m hm))
  rw [← e]
  change (X.action σ⁻¹ * X.action σ) _ = _
  rw [← map_mul, inv_mul_cancel, map_one, AddMonoid.End.one_apply]

theorem aux_lem_157 (h : AuxNs3529 X.Ω X.lattice q F) : AuxNs6166 k X.Ω q F := ⟨h.1, fun l => by
  obtain ⟨a, ha⟩ := AuxNs4764.aux_eq_lem_13947 (aux_lem_4014 l)
  have e := h.2 _ (X.exponent a (AuxNs4764.aux_iff_lem_1106.2 ⟨l, ha⟩))
  rwa [show aux_sym_152 (k • a) = k • aux_sym_152 a from map_nsmul linearMapDef_43 k a, ha, ← Nat.cast_smul_eq_nsmul ℝ] at e⟩

end AuxNs3983

theorem aux_lem_16386 (cut : matrixComplexDef_189) : auxDef_6928 := by
  refine ⟨fun t => auxDef_1742 t (2 * (t * t)) ^ 2, by unfold auxDef_1742; fun_prop,
    fun g k r t Γ X ht r₀ hr h => ?_⟩
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.auxDef_9748 (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.auxDef_9748 (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.auxDef_9748 (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := cut g (2 * (r * k)) X.Ω H {G | AuxNs6166 _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.aux_sym_5808
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.aux_lem_157 hF).aux_sym_226 r₀).aux_lem_28127 X.aux_sym_5808 (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha => mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show auxDef_1742 g (2 * (r * k)) ^ 2 ≤
      auxDef_1742 t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold auxDef_1742
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (auxDef_1742 t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (auxDef_1742 t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.auxDef_14128) : a ∈ X.auxDef_3188 (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.auxDef_3188 (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.auxDef_3188 (r ^ 2)) : ∃ l, (c : ℝ) • (aux_sym_152 a - e (aux_sym_152 a)) = (k : ℝ) • aux_sym_5846 l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.aux_iff_lem_576.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, aux_eq_lem_10001, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := aux_lem_6292 (e := e) fun l => by
    obtain ⟨a, ha⟩ := AuxNs4764.aux_eq_lem_13947 (aux_lem_4014 l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent a (AuxNs4764.aux_iff_lem_1106.2 ⟨l, ha⟩)))
    rw [show aux_sym_152 (k • a) = k • aux_sym_152 a from map_nsmul linearMapDef_43 k a, ha, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [aux_lem_8507, aux_eq_lem_10001, aux_eq_lem_10001, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.auxDef_3188 (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := AuxNs4764.aux_eq_lem_13947 (aux_lem_4014 l)
    convert X.exponent b (AuxNs4764.aux_iff_lem_1106.2 ⟨l, hb⟩) using 1
    refine AuxNs4764.aux_injective_lem_41 ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul linearMapDef_43 c _).trans (((congrArg _ (map_sub linearMapDef_43 _ _)).trans hl).trans
      (map_nsmul linearMapDef_43 k b).symm)
  replace range (a) : p a ∈ X.auxDef_3188 (r ^ 2) := by
    rw [← X.aux_iff_lem_576, ← mem, hp, ← map_smul]
    exact range _
  have aux_sym_6777 (a b : aux_sym_9092 (Fin g)) : sym (aux_sym_152 a) (aux_sym_152 b) = aux_sym_4960 a b := by simp [sym, aux_sym_4960, aux_sym_152, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by rw [hp, hA], fun a b => ?_, fun a => AuxNs4764.aux_injective_lem_41 ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← aux_sym_6777, ← aux_sym_6777, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => aux_eq_zero_lem_960 X.aux_sym_5808 hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (index (X.aux_mem_lem_2689 r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end AuxNs4304
