import Proofs.IntermediateField.IntermediateFieldPadicMvpolyLt
import Proofs.Matrix.MatrixDetTraceEq3

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace aux_sym_6671.AuxNs2111.AuxNs176
open Matrix MvPolynomial IntermediateField
open AuxNs6498 (aux_sym_10430 aux_sym_79 AuxStruct121 DerivationMatrixDetStruct aux_sym_360 AuxNs38 Lift)
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} [hp : Fact p.Prime] {u u' : aux_sym_10408 p} {w : aux_sym_360 p} {D : AuxStruct54} {C : D.AuxNs171}

omit hp in
theorem of_ring_hom_complex_lem_21 {R : Type} [CommRing R] (f : R →+* ℂ) {r : R} (h : IsAlgebraic ℤ r) : IsAlgebraic ℚ (f r) :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (h.algHom f.toIntAlgHom)
theorem complex_mem_of_power_series_ring_hom_lem {e : PowerSeries u.W →+* ℂ} {V : ValuationSubring ℂ} (h : ∀ f, e f ∈ V) (i : (p : ℂ)⁻¹ ∈ V) (q : ℚ) : (q : ℂ) ∈ V := by
  obtain ⟨n, t, ht⟩ := (aux_sym_6671.AuxNs3605.G.aux_ne_zero_lem_766 u).2 (x := (q.den : u.W)) (Nat.cast_ne_zero.2 q.den_nz)
  have a := congrArg (e.comp PowerSeries.C) ht
  rw [map_mul, map_pow, map_natCast, map_natCast] at a
  rw [Rat.cast_def, ← a, div_eq_mul_inv, mul_inv, ← _root_.inv_pow, ← map_units_inv]
  exact mul_mem (intCast_mem V _) (mul_mem (pow_mem i n) (h _))
theorem aux_lem_10085 {e : PowerSeries u.W →+* ℂ} (h : ∀ f, IsAlgebraic ℚ (e f) → e f = (PowerSeries.constantCoeff f : u.W).1) {s : ℂ →+* ℂ}
    (g : AuxNs789 u e u' s) (f : ∀ a, IsAlgebraic ℚ a → s a = a) : auxDef_8454 u u' := by
  have k : ∀ b : ℤ_[p], IsAlgebraic ℚ (u.j b) → u'.j b = u.j b := fun b a => by
    have t := aux_sym_2745 (ideal_lem_2 u') (aux_sym_2693 u') (fun n => dvd_sub_comm.1 (Ideal.mem_span_singleton.1 (b.appr_spec n)))
      ((s.comp ((e.comp PowerSeries.C).comp (aux_sym_2693 u))).codRestrict u'.W fun _ => (g _).1)
    have c : e (PowerSeries.C (aux_sym_2693 u b)) = u.j b := (h _ (of_ring_hom_complex_lem_21 (e.comp PowerSeries.C) ((isAlgebraic_algHom_iff u.W.subtype.toIntAlgHom
      Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 a)))).trans (by rw [PowerSeries.constantCoeff_C]; rfl)
    exact (congrArg Subtype.val t).symm.trans ((congrArg s c).trans (f _ a))
  intro b a
  rcases le_total ‖b‖ 1 with l | l
  · exact k ⟨b, l⟩ a
  · have := k ⟨b⁻¹, (norm_inv b).trans_le (inv_le_one_of_one_le₀ l)⟩ ((map_inv₀ u.j b).symm ▸ a.inv)
    exact inv_injective ((map_inv₀ _ b).symm.trans (this.trans (map_inv₀ _ b)))
def aux_sym_995 (D : AuxStruct54) (g : aux_sym_5046 D.n ℤ_[p]) : Prop := ∀ j, ∃ γ ∈ D.aux_sym_5807 3, ∀ k k', (p : ℤ_[p]) ^ j ∣ g k k' - (γ.1 k k' : ℤ_[p])
omit hp in
theorem complex_lem_237 {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 3) : L.aux_sym_10576 D.L (L.aux_sym_7426 ℂ γ) := by
  induction h using Subgroup.closure_induction with
  | mem γ h => exact L.aux_eq_lem_13218 h.1
  | one => exact fun x => by rw [L.aux_eq_lem_9070, one_mul, mul_one, one_mulVec]
  | mul a b _ _ s t => exact L.aux_eq_lem_4990 (R := ℂ) a b ▸ s.mul t
  | inv a _ s => exact s.aux_decl_130 (L.aux_eq_lem_10532 a).1
variable {S : aux_sym_10408 p → (aux_sym_5908 → aux_sym_5046 D.n ℤ_[p]) → aux_sym_5046 D.n ℂ} {Q : MvPolynomial (Fin D.n) ℚ}
theorem aux_sym_4629 (hS : AuxNs3605 S) (i : ∀ γ ∈ D.aux_sym_5807 3, AuxStruct101 Q (AuxNs6498.aux_sym_3395 γ.1)) (q : ℚ_[p]) : ∃ P, ∀ (u : aux_sym_10408 p) g y θ, aux_sym_995 D g → Val C S u y θ →
    ∃ ρ, u.aux_sym_96 ∅ ρ ∧ (∀ σ ∈ u.G ∅, ∃ a, aux_sym_7954 C σ y y a ∧ ∀ b, a * g = g * b → ρ σ = b) ∧ ev u.j P (S u ρ) = aeval θ Q - u.j q := by
  obtain ⟨P, hP⟩ := lam D.L.c (L.aux_injective_lem_139 (R := ℚ) D.mem) Q q
  refine ⟨P, fun u g y θ c ⟨_, ρ, m, r, e⟩ => ?_⟩
  have k := aux_sym_2147 u.v.ν u.j (fun a => (u.hj a).2) D.L.c Q g fun k => let ⟨γ, h, d⟩ := c k; ⟨γ.1, fun x => ⟨complex_lem_237 h x, by
    have := i γ h ℂ (algebraMap ℚ ℂ) x
    rwa [show (AuxNs6498.aux_sym_3395 γ.1).map (algebraMap ℚ ℂ) = γ.1.map (Int.cast : ℤ → ℂ) by ext; simp] at this⟩, d⟩
  obtain ⟨g, rfl⟩ := (c 1).elim fun _ h => aux_sym_303 h.2
  have r' : u.aux_sym_96 ∅ fun σ => g⁻¹.1 * ρ σ * g.1 := ⟨r.1, by simp [r.2.1], fun σ a τ b => by simp [r.2.2.1 σ a τ b, mul_assoc],
    fun ε h => (r.2.2.2 _ (half_pos h)).imp fun b t => ⟨t.1, fun σ a f i i' => by
      have := small g⁻¹.1 g.1 (half_pos h).le (fun i j => (t.2 σ a f i j).le) i i'
      rw [mul_sub, sub_mul, mul_one, g.inv_mul] at this
      exact this.trans_lt (half_lt_self h)⟩⟩
  refine ⟨_, r', fun σ a => ⟨_, m σ a, fun b t => by rw [mul_assoc, t, g.inv_mul_cancel_left]⟩, hP u.j _ _ θ k
    ((g.isUnit.map PadicInt.Coe.ringHom.mapMatrix).map u.j.mapMatrix) ((hS.aux_sym_4255 u ∅ _ ρ (aux_decl_331 g.1) r' r fun σ _ => ?_).trans
      (congrArg (· * _) e))⟩
  refine (map_mul PadicInt.Coe.ringHom.mapMatrix _ _).symm.trans (.trans (congrArg _ ?_) (map_mul PadicInt.Coe.ringHom.mapMatrix _ _))
  rw [mul_assoc, g.mul_inv_cancel_left]
variable {s : AuxNs38} {K : IntermediateField ℚ ℂ} {N : ℕ}
theorem aux_sym_2028 (aux_sym_8947 : auxDef_8289) {g : DerivationMatrixDetStruct C s K N} {x : g.R →+* ℂ} {y E} (o : g.aux_sym_7508 x y E) (V : ValuationSubring ℂ) (m : ∀ r, x r ∈ V.toSubring)
    (t : V.toSubring →+* ℂ) (f : ringHomSubringComplexDef_2 t) (q : ∀ q : ℚ, (q : ℂ) ∈ V) : (∃ y' E', g.aux_sym_7508 (t.comp (x.codRestrict _ m)) y' E') ∧
    ∀ y' E', g.aux_sym_7508 (t.comp (x.codRestrict _ m)) y' E' → ∃ c : aux_sym_5046 D.n ℤ_[p], aux_sym_995 D c ∧ ∀ (σ σ' : aux_sym_5908) a a', (∀ z, σ z ∈ V ↔ z ∈ V) →
      (∀ z z' : V.toSubring, σ z = z' → σ' (t z) = t z') → aux_sym_7954 C σ y y a → aux_sym_7954 C σ' y' y' a' → a' * c = c * a :=
  ⟨(g.all _).2 fun a => (f ⟨_, m _⟩ (of_ring_hom_complex_lem_21 (x.comp g.o) a.isIntegral.isAlgebraic)).trans ((g.all x).1 ⟨y, E, o⟩ a),
    fun y' _ o' => aux_sym_8947 D C p V t y y' g.i (fun j => ⟨_, m (g.f j)⟩) f q (ne_zero_of_ring_hom_complex_lem_5 o).1 (ne_zero_of_ring_hom_complex_lem_5 o').1 fun j =>
      ⟨((g.fr _ _ _ o).2.2.1 j).symm, ((g.fr _ _ _ o').2.2.1 j).symm⟩⟩
variable {𝒢 : Set (DerivationMatrixDetStruct C s K N)} {𝔱 : aux_sym_5898 D.n} {𝒜 : Set (AuxStruct121 w C s 3)}
theorem AuxNs573.aux_sym_8474 (A : AuxNs573 𝒢 𝔱 𝒜) (aux_sym_9569 : aux_sym_4191 u w) (aux_sym_9957 : aux_sym_4504.auxDef_8135) (aux_sym_9226 : auxDef_14146) (aux_sym_7294 : mvpolyPowerSeriesIdealDef) (rep : auxDef_380) (aux_sym_8947 : auxDef_8289) (hS : AuxNs3605 S)
    (i : ∀ γ ∈ D.aux_sym_5807 3, AuxStruct101 Q (AuxNs6498.aux_sym_3395 γ.1)) {α : ℤ_[p]} (X : AuxStruct232 C S Q (u.j α)) {b} (hb : b ∈ 𝒜) {i₀ f₀} (c₀ : AuxNs6498.AuxStruct9 b i₀ f₀)
    {e O} (ar : AuxNs4853 u e O) {V : ValuationSubring ℂ} (l : O ≤ V.toSubring) {t : V.toSubring →+* ℂ} (aux_sym_8806 : ringHomSubringComplexDef_2 t)
    (aux_sym_7413 : ∀ f (a : V.toSubring), a.1 = e f → t a = (PowerSeries.constantCoeff f : u.W).1)
    (hV : ∀ a, a ∈ V ↔ ∃ b c : O, t (Subring.inclusion l c) ≠ 0 ∧ a * c = b) {q : ℚ_[p]}
    (hq : ∀ (u' : aux_sym_10408 p) s' (x : b.R →+* u'.W) q', AuxNs789 u e u' s' → auxDef_8454 u u' → (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) →
      aux_sym_5849 C S Q u' (fun l => x (f₀ l)) q' → q' = u'.j q) {y θ} (h_step_42991 : AuxNs6498.auxDef_8790 w C y) (v : Val C S u y θ) : aeval θ Q = u.j q := by
  obtain ⟨a, ha, g, -, j, x, E, aux_sym_10943, o⟩ := A.aux_sym_7911 y h_step_42991
  have aux_sym_4435 : ∀ r, (x r : ℂ) ∈ u.W := fun r => (u.hW _).2 ⟨(X.aux_sym_3354 u _).1 fun σ h => congrArg Subtype.val (DFunLike.congr_fun
    (A.aux_sym_35 ha aux_sym_10943.aux_sym_1184 o (σ.restrict w.V w.V fun z => by rw [aux_sym_9569, aux_sym_9569, h.1]).toRingHom (fun z => (AuxNs2111.A.aux_sym_117 aux_sym_9569).2 (by
      obtain ⟨c, m, n⟩ := u.aux_sym_4978.2 z ((aux_sym_9569 _).1 z.2)
      have := u.v.aux_sym_2268 (z - c) (-σ (z - c))
      rw [AbsoluteValue.map_neg, h.1, max_self, map_sub, h.2.1 c m, neg_sub, sub_add_sub_cancel] at this
      exact this.trans_lt n)) fun l => Subtype.ext (h.2.1 _ ((congrArg (· ∈ u.K) ((aux_sym_10943.aux_sym_1184 x y E o).2 l)).mpr (v.1.2.2 _ _)))) r), (aux_sym_9569 _).1 (x r).2⟩
  obtain ⟨F, aux_sym_849, hF⟩ := (aux_sym_7294 p u w aux_sym_9569 _ a.R a.t ⟨a.aux_sym_6746, a.aux_sym_7045⟩ (A.dom a ha) a.aux_sym_4369).2 ((w.V.subtype.comp x).codRestrict u.W aux_sym_4435)
  have aux_sym_10544 : ∀ f, e f ∈ V.toSubring := fun f => l ((ar.int _).2 (isIntegral_algebraMap (x := (⟨_, f, rfl⟩ : e.range))))
  have aux_sym_10896 : ∀ f, IsAlgebraic ℚ (e f) → e f = (PowerSeries.constantCoeff f : u.W).1 := fun f h =>
    (aux_sym_8806 ⟨_, aux_sym_10544 f⟩ h).symm.trans (aux_sym_7413 f _ rfl)
  have x0 : t.comp (((e.comp F).comp j).codRestrict _ fun _ => aux_sym_10544 _) = w.V.subtype.comp (x.comp j) := RingHom.ext fun r =>
    (aux_sym_7413 (F (j r)) _ rfl).trans (congrArg Subtype.val (DFunLike.congr_fun aux_sym_849 (j r)))
  obtain ⟨E₀, h_step_41578⟩ := aux_sym_10943 x y E o
  obtain ⟨y₁, E₁, o₁⟩ := (g.all ((e.comp F).comp j)).2 fun c => (aux_sym_8806 ⟨_, aux_sym_10544 _⟩ (of_ring_hom_complex_lem_21 (((e.comp F).comp j).comp g.o)
    c.isIntegral.isAlgebraic)).symm.trans ((DFunLike.congr_fun x0 (g.o c)).trans ((g.all _).1 ⟨y, E₀, h_step_41578⟩ c))
  let 𝔽 : Subfield ℂ := ⨅ σ : aux_sym_6963 e, RingHom.eqLocusField σ.1.toRingHom (RingHom.id ℂ)
  have mF : ∀ z, z ∈ 𝔽 ↔ ∀ σ ∈ aux_sym_6963 e, σ z = z := fun z => Subfield.mem_iInf.trans Subtype.forall
  have aux_sym_8653 : ∀ f, e f ∈ 𝔽 := fun f => (mF _).2 fun σ h => h f
  have sF : {σ : aux_sym_5908 | ∀ z ∈ 𝔽, σ z = z} = aux_sym_6963 e := Set.ext fun σ => ⟨fun h f => h _ (aux_sym_8653 f), fun h z m => (mF z).1 m σ h⟩
  have aux_sym_3994 : e (PowerSeries.C (aux_sym_2693 u α)) = u.j α := (aux_sym_10896 _ (of_ring_hom_complex_lem_21 (e.comp PowerSeries.C) ((isAlgebraic_algHom_iff u.W.subtype.toIntAlgHom
      Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 X.al)))).trans (by rw [PowerSeries.constantCoeff_C]; rfl)
  obtain ⟨ρ, h_step_39399, h_step_43338⟩ := (rep D C p).2.2 𝔽 y₁ ⟨(ne_zero_of_ring_hom_complex_lem_5 o₁).1, X.aux_sym_10622 _ (aux_sym_3994 ▸ aux_sym_8653 _), fun k k' => by
    have := (aux_lem_24538 o₁).aux_decl_448 k' k
    rw [aux_sym_638] at this
    rw [this]; exact div_mem (aux_sym_8653 _) (aux_sym_8653 _)⟩
  rw [sF] at h_step_43338
  replace h_step_39399 : ∀ σ ∈ aux_sym_6963 e, aux_sym_7954 C σ y₁ y₁ (ρ σ) := fun σ h => h_step_39399 σ (sF.ge h)
  obtain ⟨P, hP⟩ := aux_sym_4629 (C := C) hS i q
  obtain ⟨c, cc, hc⟩ := (aux_sym_2028 (p := p) aux_sym_8947 o₁ V (fun _ => aux_sym_10544 _) t aux_sym_8806 fun r => (hV r).2 ⟨r.num, r.den, by
    rw [map_natCast, map_natCast]; exact Nat.cast_ne_zero.2 r.den_nz, by
      rw [SubringClass.coe_natCast, SubringClass.coe_intCast]; exact_mod_cast r.mul_den_eq_num⟩).2 y E₀ (x0.symm ▸ h_step_41578)
  obtain ⟨ρ₀, r₀, m₀, e₀⟩ := hP u c y θ cc v
  rw [← sub_eq_zero, ← e₀]
  refine hS.aux_sym_8474 u e O (t.comp (Subring.inclusion l)) ρ ρ₀ P ar ⟨h_step_43338.1, h_step_43338.2.1, fun ε h => (h_step_43338.2.2 ε h).imp fun _ h => ⟨trivial, h.2⟩⟩
    (fun V' m pi σ h n => ?_) (fun f a h => aux_sym_7413 f _ h) r₀ (fun σ h σ' h' k => ?_) fun u' s' ρ' g' r' k' => ?_
  · obtain ⟨t', ft', z⟩ := aux_sym_9226.2.2.2 V' (complex_mem_of_power_series_ring_hom_lem m pi)
    obtain ⟨⟨y', E', o'⟩, H⟩ := aux_sym_2028 (p := p) aux_sym_8947 o₁ V' (fun _ => m _) t' ft' (complex_mem_of_power_series_ring_hom_lem m pi)
    obtain ⟨c, cc, hc⟩ := H y' E' o'
    have := hc σ (RingEquiv.refl ℂ) _ 1 (aux_sym_472 V' n) (fun a a' q => (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((z (a' - a)).2
      (by rw [AddSubgroupClass.coe_sub, ← q]; exact n _ a.2)))).symm) (h_step_39399 σ h) ⟨fun _ => 1, (C.one y' (ne_zero_of_ring_hom_complex_lem_5 o').1 _ _).2
        ⟨1, one_mem _, by simp [aux_sym_47], fun _ _ _ _ => by simp⟩, fun _ k k' => by
          by_cases d : k = k' <;> simp [one_apply, d]⟩
    exact ((cc 1).elim fun _ h => aux_sym_303 h.2).mul_left_cancel (by rw [← this, one_mul, mul_one])
  · obtain ⟨a', m', z⟩ := m₀ σ' h'
    have fx : ∀ a ∈ e.range, σ a = a := fun _ ⟨f, q⟩ => q ▸ h f
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := iff_of_ring_hom_subring_lem l t hV (fun a m => (ar.int _).2 (aux_sym_7285 _ fx ((ar.int _).1 m)))
      (fun a m => (ar.int _).2 (aux_sym_7285 _ (fun a m => σ.symm_apply_eq.2 (fx a m).symm) ((ar.int _).1 m))) k
    exact z _ (hc σ σ' _ _ aux_sym_5336 aux_sym_5555 (h_step_39399 σ h) m')
  obtain ⟨τ, hτ⟩ := aux_sym_9226.2.2.1 s'
  obtain ⟨aux_sym_2424, iso⟩ := (aux_sym_9226.2.1 p u').1 τ
  obtain ⟨s₂, rfl⟩ : ∃ s₂ : ℂ →+* ℂ, s' = τ.toRingHom.comp s₂ := ⟨τ.symm.toRingHom.comp s', RingHom.ext fun a => by simp⟩
  have f₂ : ∀ a, IsAlgebraic ℚ a → s₂ a = a := fun a h => τ.injective (hτ a h).symm
  have g₂ : AuxNs789 u e aux_sym_2424 s₂ := fun f => by
    rw [aux_sym_2424.hW, ← iso.1, ← iso.2, ← u'.hW]; exact g' f
  have aux_sym_4870 := aux_lem_10085 aux_sym_10896 g₂ f₂
  obtain ⟨w₂, p₂, -⟩ := (aux_sym_9226.2.1 p aux_sym_2424).2
  obtain ⟨aux_sym_4713⟩ := ideal_ring_hom_nonempty_lem p₂
  haveI := aux_decl_91 w₂.V
  obtain ⟨x₂, i₂, q₂⟩ := A.aux_sym_192 ha aux_sym_9957 hb aux_sym_10943.aux_sym_1184 c₀ (ideal_lem_2 aux_sym_2424) aux_sym_4713 (((s₂.comp e).comp F).codRestrict aux_sym_2424.W fun _ => (g₂ _).1)
    fun r d => hF r ((g₂ _).2.1 ((aux_sym_3055 aux_sym_2424).1 d))
  obtain ⟨⟨y₂, E₂, o₂⟩, H⟩ := aux_sym_2028 (p := p) aux_sym_8947 o₁ ⊤ (fun _ => trivial) (s₂.comp (Subring.subtype _)) (fun a => f₂ a) fun _ => trivial
  obtain ⟨c₂, h_step_606, hc₂⟩ := H y₂ E₂ o₂
  have pt : aux_sym_3628 C y₂ fun l => x₂ (f₀ l) := (aux_lem_24538 o₂).aux_sym_10448 fun l => congrArg Subtype.val (q₂ l)
  obtain ⟨θ₂, v₂⟩ := X.val (u := aux_sym_2424) (aux_sym_4870 _ X.al ▸ (aux_sym_2424.hj _).1) pt fun l => ((aux_sym_2424.hW _).1 (x₂ _).2).1
  obtain ⟨ρ₂, r₂, m₂, e₂⟩ := hP aux_sym_2424 c₂ y₂ θ₂ h_step_606 v₂
  rw [hq aux_sym_2424 s₂ x₂ _ g₂ aux_sym_4870 i₂ ⟨y₂, θ₂, pt, v₂, rfl⟩, sub_self] at e₂
  rw [hS.nat aux_sym_2424 u' τ.toRingHom ∅ ∅ ρ₂ ρ' iso.1 (fun a => (iso.2 a).2) r₂ r' fun σ₂ h₂ σ' h' k => ?_,
    ← show τ.toRingHom.comp aux_sym_2424.j = u'.j from RingHom.ext fun b => AuxNs2111.A.eq_of_ring_hom_complex_lem aux_sym_2424 u' τ.toRingHom iso.1 b]
  · exact (hom_eval₂ P aux_sym_2424.j τ.toRingHom _).symm.trans ((congrArg _ e₂).trans (map_zero _))
  have fx : ∀ f, σ₂ (s₂ (e f)) = s₂ (e f) := fun f => h₂.2.1 _ ((aux_sym_2424.hW _).1 (g₂ f).1).1
  obtain ⟨σ, hσ⟩ := aux_decl_44 s₂ e.range ar.alg σ₂ fun _ ⟨f, q⟩ => q ▸ fx f
  have h : σ ∈ aux_sym_6963 e := fun f => s₂.injective ((hσ _).trans (fx f))
  obtain ⟨a', m', z⟩ := m₂ σ₂ h₂
  exact (k' σ h σ' h' fun a a' q => k ⟨s₂ a, trivial⟩ ⟨s₂ a', trivial⟩ ((hσ a).symm.trans (congrArg s₂ q))).trans
    (z _ (hc₂ σ σ₂ _ _ (fun _ => Iff.rfl) (fun a a' q => (hσ a).symm.trans (congrArg s₂ q)) (h_step_39399 σ h) m')).symm
omit hp in
theorem aux_sym_281 (aux_sym_9957 : aux_sym_4504.auxDef_8135) (aut : aux_sym_9078.F.auxDef_11238) (fn : auxDef_5492) (good : AuxNs5964.auxDef_1748) (aux_sym_1818 : primeComplexDef_7) (aux_sym_9226 : auxDef_14146) (aux_sym_1697 : powerSeriesRingHomSubringDef) (aux_sym_6348 : mvpolyComplexAevalDef_5)
    (aux_sym_7294 : mvpolyPowerSeriesIdealDef) (rep : auxDef_380) (inr : auxDef_13513) (aux_sym_8947 : auxDef_8289) (aux_sym_8472 : auxDef_5913) (S : aux_sym_10109) (env : aux_sym_4504.primeComplexDef S) : auxDef_7877 S := fun D aux_sym_10991 => by
  obtain ⟨G, c, ζ, al, ev⟩ := env D aux_sym_10991
  obtain ⟨ad, cn, -⟩ := G.aux_sym_7269
  have le : D.aux_decl_364 D.y₀ ≤ G.𝔱 := sInf_le ad.2
  obtain ⟨k, ⟨-, fd, aux_sym_2634, rk⟩, -⟩ := (good D (S.C D)).2 D.y₀ ⟨ad.1, Submodule.span_eq_bot.2 fun _ ⟨x, m, x', m', e⟩ =>
    e.trans ((cn x).1 (le m) x' (le m'))⟩
  haveI := G.aux_sym_7617.2.2.2.fin.2.1
  haveI := adjoin.finiteDimensional al.isIntegral
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := AuxNs2111.A.aux_sym_168 (k ⊔ (G.K₁ ⊔ ℚ⟮ζ⟯))
  refine ⟨c + 2, z, aux_sym_7014, fun p hp u w aux_sym_4141 Q y y' θ θ' hc cp hz aux_sym_9569 hS hQ i i' v v' => ?_⟩
  have hK := fun a (h : a ∈ G.K₁ ⊔ ℚ⟮ζ⟯) => aux_sym_619 u.j.fieldRange hz a ((le_sup_right : _ ≤ k ⊔ _) h)
  obtain ⟨e, e1, rfl⟩ := ev p u.v (by omega) cp (by
    obtain ⟨b, rfl⟩ := hK ζ ((le_sup_right : _ ≤ G.K₁ ⊔ _) (mem_adjoin_simple_self ℚ ζ))
    exact AuxNs2111.A.eq_of_ring_hom_complex_lem u u u.v.σ.toRingHom (fun a => (u.v.fr a).1) b)
  obtain rfl : w = e.w := by
    have : w.V = e.w.V := ValuationSubring.ext _ _ fun x => (aux_sym_9569 x).trans (e1 ▸ (e.aux_sym_3482 x).symm)
    generalize e.w = w' at this
    cases w; cases w'; cases this; rfl
  obtain ⟨α, a1, a2⟩ : ∃ α : ℤ_[p], IsAlgebraic ℚ (u.j α) ∧ ∀ F : Subfield ℂ, u.j α ∈ F → z ∈ F := by
    obtain ⟨b, rfl⟩ := hz
    rcases le_total ‖b‖ 1 with l | l
    · exact ⟨⟨b, l⟩, aux_sym_7014, fun _ => id⟩
    · exact ⟨⟨b⁻¹, (norm_inv b).trans_le (inv_le_one_of_one_le₀ l)⟩, (map_inv₀ u.j b).symm ▸ aux_sym_7014.inv,
        fun F h => inv_mem_iff.1 (map_inv₀ u.j b ▸ h)⟩
  have a3 := fun F h a (m : a ∈ k) => aux_sym_619 F (a2 F h) a ((le_sup_left : k ≤ _) m)
  obtain ⟨n1, aux_sym_6544⟩ := inr D (S.C D) p
  obtain ⟨aux_sym_6544, aux_sym_1186⟩ := aux_sym_6544 _ _ ad cn
  obtain ⟨m0, m1⟩ := aux_sym_8472 D (S.C D) p aux_sym_4141 hS
  have X : AuxStruct232 (S.C D) aux_sym_4141 Q (u.j α) := ⟨a1, fun F h => a3 F h _ aux_sym_2634, fun τ y y' v h m => by
    obtain ⟨a, k, -⟩ := (rep D (S.C D) p).1 τ y y' v m
    obtain ⟨i, n⟩ := Function.ne_iff.1 (((S.C D).base 3 three_pos dvd_rfl).1.model.ne _ ad.1)
    have f := a3 (RingHom.eqLocusField τ.toRingHom (RingHom.id ℂ)) h
    obtain ⟨v₀, m₀⟩ := (aux_sym_3628.aux_decl_157 ad.1 n).aux_sym_6215 (aux_sym_3628.aux_decl_157 ad.1 n) (f _ aux_sym_2634) fun j => f _ (rk j i)
    exact ⟨a, k, ((rep D (S.C D) p).2.1 τ y y' a k).1.map PadicInt.Coe.ringHom.mapMatrix, aux_sym_1186 τ v₀ y y' a m₀ k⟩,
    m0, (m1 Q hQ).1, (m1 Q hQ).2.1, (m1 Q hQ).2.2, fun u a => aux_sym_1818 p u a (by omega)⟩
  have A := aux_sym_1979 aux_sym_9957 e fun a ha x => ((aux_sym_7294 p u _ aux_sym_9569 _ a.R a.t ⟨a.aux_sym_6746, a.aux_sym_7045⟩ (e.fld_1150.phi _ a ha).1 a.aux_sym_4369).1 x).imp fun _ => And.right
  obtain ⟨b, hb, g, -, ι, φ, δ, n, aux_sym_10943, aux_sym_4565, hk, fx, aux_sym_9748⟩ := A.ord
  obtain ⟨f, O, V, l, t, ar, aux_sym_8806, aux_sym_7413, hV⟩ := aux_sym_1697 p u
  obtain ⟨q, hq⟩ := A.aux_sym_3790 aux_sym_9569 (fun a h => hK a ((le_sup_left : _ ≤ _ ⊔ ℚ⟮ζ⟯) h)) hb aux_sym_10943 aut aux_sym_7294 fn X aux_sym_4565 hk (aux_sym_6544 δ ⟨hk.2.2.elim fun β h =>
    (rank_of_isUnit δ (IsUnit.of_mul_eq_one β h.2.2.1)).trans (Fintype.card_fin _), rfl, hk.2.1⟩ fx) aux_sym_9748 aux_sym_6348 f
  have := fun y θ => A.aux_sym_8474 aux_sym_9569 aux_sym_9957 aux_sym_9226 aux_sym_7294 rep aux_sym_8947 hS (fun γ h => n1 γ h Q hQ) X hb aux_sym_10943.aux_sym_1184 ar l aux_sym_8806 aux_sym_7413 hV hq (y := y) (θ := θ)
  exact (this y' θ' i' v').trans (this y θ i v).symm

end aux_sym_6671.AuxNs2111.AuxNs176
