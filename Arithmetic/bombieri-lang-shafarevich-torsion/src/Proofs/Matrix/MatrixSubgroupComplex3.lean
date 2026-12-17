import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixSubgroupComplexEq4
import Proofs.Matrix.MatrixLinearMapComplex19

namespace AuxNs4304.AuxNs98

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 aux_sym_1701 Matrix AuxNs3983

open private AuxNs6166.aux_eq_zero_lem_272 from Proofs.Matrix.MatrixLinearMapComplex19

namespace AuxNs4224

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : AuxNs3983 g k Γ)

noncomputable def auxDef_10295 (a : V (Fin g)) : AddSubgroup (V (Fin g)) := AddSubgroup.zmultiples a ⊔ X.auxDef_170

noncomputable def auxDef_4145 (r : ℕ) (a : V (Fin g)) : AddSubgroup (V (Fin g)) :=
  complexDef_442 (S := {F | AuxNs3529 X.Ω X.lattice (r ^ 2) F}) (fun _ h => h.aux_lem_407) (auxDef_10295 X a)

variable {X}

theorem aux_lem_15991 (ad : AuxNs5962) {σ : Γ} {u u' v v' : V (Fin g)} (hu : X.auxDef_8468 σ u u') (aux_sym_6589 : X.auxDef_8468 σ v v') :
    X.auxDef_8468 σ (u + v) (u' + v') := by
  have h₀ := ad _ _ _ X σ _ _ _ _ aux_sym_6589 aux_sym_6589
  have h₁ := ad _ _ _ X σ _ _ _ _ h₀ aux_sym_6589
  simpa using ad _ _ _ X σ _ _ _ _ hu h₁

theorem aux_lem_14947 (un : AuxNs3325) (ad : AuxNs5962) {a : V (Fin g)} (fa : X.AuxNs5938 a) (σ : Γ) {m : V (Fin g)}
    (hm : m ∈ auxDef_10295 X a) : X.auxDef_8468 σ m m := by
  have h₀ : X.auxDef_8468 σ 0 0 := by simpa using ad _ _ _ X σ _ _ _ _ (fa σ) (fa σ)
  let T : AddSubgroup (V (Fin g)) :=
    { carrier := {u | X.auxDef_8468 σ u u}
      zero_mem' := h₀
      add_mem' := fun hu aux_sym_6589 => aux_lem_15991 ad hu aux_sym_6589
      neg_mem' := fun hu => by simpa using ad _ _ _ X σ _ _ _ _ h₀ hu }
  have period {x} (hx : x ∈ X.auxDef_170) : x ∈ T :=
    ((un _ _ _ X σ).1 0 0 x x h₀ (by simpa using hx)).2 (by simpa using hx)
  exact (sup_le (AddSubgroup.zmultiples_le.2 (fa σ)) fun _ => period) hm

theorem aux_mem_lem_2720 (ex : AuxNs648) (un : AuxNs3325) (ad : AuxNs5962) {a : V (Fin g)} (fa : X.AuxNs5938 a)
    (r₀ : r ≠ 0) (hr : Even r) {σ : Γ} {y y' : V (Fin g)} (hy : y ∈ auxDef_4145 X r a) (h : X.auxDef_8468 σ y y') :
    y' ∈ auxDef_4145 X r a := by
  intro F hF x hz
  obtain ⟨G, hG, c⟩ := X.aux_lem_28993 σ⁻¹ r₀ hr hF
  obtain ⟨x', hx⟩ := ex _ _ _ X σ⁻¹ x
  have zero_iff {u u' : V (Fin g)} (h : X.auxDef_8468 σ⁻¹ u u') : F u = 0 ↔ G u' = 0 := by
    obtain ⟨κ, aux_sym_6518, hκ⟩ := h r r₀ hr
    rw [← (σ⁻¹ : Γ).1.map_eq_zero_iff, hκ F G hF hG c, mul_eq_zero, or_iff_right aux_sym_6518]
  refine (zero_iff (aux_lem_15991 ad hx ((un _ _ _ X σ).2.2 y y' h))).2 (hy G hG x' fun m hm => ?_)
  exact (zero_iff (aux_lem_15991 ad hx (aux_lem_14947 un ad fa σ⁻¹ hm))).1 (hz m hm)

theorem aux_eq_zero_lem_322 {F : V (Fin g) → ℂ} (r₀ : r ≠ 0) (hF : AuxNs3529 X.Ω X.lattice (r ^ 2) F) {a : V (Fin g)}
    (z : ∀ j : ℕ, F (j • a) = 0) {m : V (Fin g)} (hm : m ∈ auxDef_10295 X a) : F m = 0 := by
  have h₂ : AuxNs6166 (2 * k) X.Ω (r ^ 2) F := ⟨hF.1, fun l => by
    have e : ((2 * k : ℕ) : ℝ) • aux_sym_5846 l = (k : ℝ) • aux_sym_5846 ((2 : ℤ) • l) := by
      rw [aux_eq_lem_10001, smul_smul]
      push_cast
      ring_nf
    rw [e]
    exact (X.aux_lem_157 hF).period _⟩
  obtain ⟨_, ⟨n, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hm
  have aux_sym_5690 := AuxNs6166.aux_eq_zero_lem_272 X.aux_sym_5808 (even_two_mul k) (mul_ne_zero two_ne_zero X.ne_zero) h₂
    (pow_ne_zero 2 r₀) z n
  have t := congrFun (hF.2 b hb) (n • a)
  rw [aux_sym_5690, aux_sym_79] at t
  exact (mul_eq_zero.1 t).resolve_left (aux_ne_zero_lem_866 _)

end AuxNs4224

theorem aux_sym_1387 : AuxNs648 → AuxNs3325 → AuxNs5962 → AuxNs4224 := by
  intro ex un ad g k Γ X r t a ht r₀ hr fa aux_sym_4826
  obtain ⟨F₀, hF₀, z₀, h_step_54950⟩ : ∃ F, AuxNs3529 X.Ω X.lattice (r ^ 2) F ∧ (∀ j : ℕ, F (j • a) = 0) ∧ F ≠ 0 := by
    simpa [auxDef_2291] using aux_sym_4826
  unfold aux_sym_5676
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H₀ := AuxNs4224.auxDef_4145 X r a
  let H := H₀.comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (b) : (2 * r : ℝ) • b ∈ H ↔ b ∈ H₀ := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • b ∈ H₀ ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := aux_lem_4143 g (2 * (r * k)) X.Ω H
    {G | AuxNs6166 _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.aux_sym_5808
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.aux_lem_157 hF).aux_sym_226 r₀).aux_lem_28127 X.aux_sym_5808 (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀
          (hy _ ⟨hu, fun b hb => mul_eq_zero_of_left (hb F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show auxDef_1742 g (2 * (r * k)) ^ 2 ≤
      auxDef_1742 t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold auxDef_1742
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (auxDef_1742 t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (auxDef_1742 t _ ^ 2).factorial = c at hd c₀ ⊢
  have h_step_8864 {b} (hb : b ∈ AuxNs4224.auxDef_10295 X a) : b ∈ H₀ := fun _ _ _ z => z b hb
  have period {b} (hb : b ∈ X.lattice) : aux_sym_152 b ∈ H₀ := h_step_8864 (AddSubgroup.mem_sup_right ⟨b, hb, rfl⟩)
  replace index {y} (hy : y ∈ H₀) : ∃ l, (c : ℝ) • (y - e y) = (k : ℝ) • aux_sym_5846 l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 hy)
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, aux_eq_lem_10001, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := aux_lem_6292 (e := e) fun l => by
    obtain ⟨b, hb⟩ := AuxNs4764.aux_eq_lem_13947 (aux_lem_4014 l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent b (AuxNs4764.aux_iff_lem_1106.2 ⟨l, hb⟩)))
    rw [show aux_sym_152 (k • b) = k • aux_sym_152 b from map_nsmul linearMapDef_43 k b, hb, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [aux_lem_8507, aux_eq_lem_10001, aux_eq_lem_10001, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  have h_step_8596 {b : aux_sym_9092 (Fin g)} (hb : aux_sym_152 b ∈ H₀) : c • b - p (c • b) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index hb
    obtain ⟨b', hb'⟩ := AuxNs4764.aux_eq_lem_13947 (aux_lem_4014 l)
    convert X.exponent b' (AuxNs4764.aux_iff_lem_1106.2 ⟨l, hb'⟩) using 1
    refine AuxNs4764.aux_injective_lem_41 ?_
    rw [← hp, ← hb', Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul linearMapDef_43 c _).trans (((congrArg _ (map_sub linearMapDef_43 _ _)).trans hl).trans
      (map_nsmul linearMapDef_43 k b').symm)
  have range' (x) : e x ∈ H₀ := (mem _).1 (by rw [← map_smul]; exact range _)
  have h_step_51140 (b) : aux_sym_152 (p b) ∈ H₀ := by rw [hp]; exact range' _
  have aux_sym_940 {b b' : aux_sym_9092 (Fin g)} (σ : Γ) (hb : aux_sym_152 b ∈ H₀) (h : X.action σ b = b') : aux_sym_152 b' ∈ H₀ :=
    AuxNs4224.aux_mem_lem_2720 ex un ad fa r₀ hr hb ((un _ _ _ X σ).2.1 b b' h)
  have aux_sym_6777 (b b' : aux_sym_9092 (Fin g)) : sym (aux_sym_152 b) (aux_sym_152 b') = aux_sym_4960 b b' := by simp [sym, aux_sym_4960, aux_sym_152, dotProduct]
  refine ⟨p, e, ⟨he.linear.imp fun A hA b => by rw [hp, hA], fun b b' => ?_, fun b => AuxNs4764.aux_injective_lem_41 ?_, ?_,
    fun l hl => ?_, fun σ b => ?_⟩, hp, c • a, ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← aux_sym_6777, ← aux_sym_6777, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h_step_54950 (aux_eq_zero_lem_960 X.aux_sym_5808 hF₀.1 fun b => ?_)
    simpa using h_step_51140 b F₀ hF₀ 0 fun m hm => by simpa using AuxNs4224.aux_eq_zero_lem_322 r₀ hF₀ z₀ hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (h_step_8596 (period hl))
  · obtain ⟨b₀, hb₀⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • b)))
    refine ⟨c • b₀, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (h_step_8596 (aux_sym_940 σ (h_step_51140 _) hb₀.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb₀, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨l, hl⟩ := index (h_step_8864 (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a)))
    obtain ⟨b, hb⟩ := AuxNs4764.aux_eq_lem_13947 (aux_lem_4014 l)
    refine AuxNs3983.aux_iff_lem_123.2 ⟨k • b, X.exponent b (AuxNs4764.aux_iff_lem_1106.2 ⟨l, hb⟩), ?_⟩
    rw [show aux_sym_152 (k • b) = k • aux_sym_152 b from map_nsmul linearMapDef_43 k b, hb, ← Nat.cast_smul_eq_nsmul ℝ, ← hl, map_nsmul,
      smul_sub, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

end AuxNs4304.AuxNs98
