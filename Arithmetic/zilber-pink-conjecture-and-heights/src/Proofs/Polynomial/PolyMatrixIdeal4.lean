import Proofs.Polynomial.PolyMatrixIdeal
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixSubringLe2
import Proofs.PowerSeries.PowerSeriesMatrixIdeal2
import Proofs.NumberField.NumberFieldPolyMatrix38
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_3159
open Matrix aux_sym_6424 Polynomial
theorem aux_lem_20984 (hW : auxDef_6781) (hI : aux_sym_5566.subringDef_17) (hC : aux_sym_5566.subringDef_12) (hF : AuxNs2424.auxDef_7137) (hT : AuxNs2424.polyRingHomEvalDef_6) : auxDef_13819 := fun s => by
  obtain ⟨c0, c, -, h0⟩ := s.hH.1.aux_le_lem_9319
  obtain ⟨c1, -, h1⟩ := hI _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hC _ _ s.H s.hH.1
  obtain ⟨aux_sym_10146, -, h3⟩ := hF _ _ s.H s.hH.1
  obtain ⟨aux_sym_10046, -, h4⟩ := hT _ _ s.H s.hH.1
  refine ⟨c0 + c1 + c2 + aux_sym_10146 + (s.s.N * aux_sym_10046 + aux_sym_10046), by omega, ?_⟩
  rintro p e rfl hc r Λ b
  have pp := e.v.hp.1
  have hp : ¬ IsUnit (p : e.W) := (IsLocalRing.mem_maximalIdeal _).1
    ((IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal e.W) bot_ne_top).le (aux_sym_211 r.aux_sym_9569.1.1))
  have ok : ∀ c, c < p → aux_sym_5566.AuxNs149 c e.W.toSubring := fun c h => by
    obtain ⟨a, t⟩ := (of_prime_lem_152 pp hp h).exists_left_inv
    exact ⟨a.1, a.2, by simpa using congrArg e.W.subtype t⟩
  have aux_sym_3308 := (hW.2 p e).1
  have hι : Function.Injective e.W.subtype := Subtype.val_injective
  have hσ : e.σ.toRingHom.comp e.W.subtype = e.W.subtype.comp e.ringHomDef_149 := RingHom.ext fun _ => rfl
  have p0 : (p : e.K) ≠ 0 := e.hϖ ▸ e.ϖ.ne_zero
  have h_step_10282 := h0 c0 le_rfl e.W (of_prime_lem_152 pp hp (by omega))
  have γ := (h_step_10282.map e.W.subtype).toAuxStruct77
  have h_step_45114 := ((h_step_10282.map e.W.subtype).map (C : e.K →+* e.K[X])).toAuxStruct77
  let 𝒦 := aux_sym_1121 Λ e.W.toSubring γ
  let 𝒢 := aux_sym_1121 Λ ⊤ γ
  let ℒ := aux_sym_1121 Λ (mapRingHom e.W.subtype).range h_step_45114
  let σ := aux_sym_2578 (n := e.s.N) e.σ.toRingHom
  let ι := aux_sym_2578 (n := e.s.N) e.W.subtype
  let π := fun ν => aux_sym_9199 e.H ν e.ϖ
  have h_step_33640 : ∀ ν, σ (π ν) = π ν := aux_eq_lem_7254 e
  have sj : ∀ x, ∃ y, σ y = x := fun x => ⟨_, eq_of_ring_hom_lem_142 e.σ x⟩
  have aux_sym_9204 : ∀ x, σ x ∈ 𝒦 ↔ x ∈ 𝒦 := fun x => ⟨fun h => Eq.mp (congrArg (· ∈ 𝒦) (eq_of_ring_hom_lem_142 e.σ.symm x))
    (aux_sym_5801 (A := e.W.toSubring) (A' := e.W.toSubring) e.σ.symm.toRingHom γ.two (fun a h => (aux_sym_8799 e _).1 (Eq.mpr (congrArg (· ∈ e.W) (e.σ.apply_symm_apply a)) h)) h),
    aux_sym_5801 (A := e.W.toSubring) (A' := e.W.toSubring) e.σ.toRingHom γ.two fun a => (aux_sym_8799 e a).2⟩
  have aux_sym_6872 : ∀ x ∈ 𝒢, σ x ∈ 𝒢 := fun x => aux_sym_5801 (A := ⊤) (A' := ⊤) e.σ.toRingHom γ.two fun _ _ => trivial
  have aux_sym_3208 : ∀ x ∈ 𝒦, x ∈ 𝒢 := fun x => aux_sym_5801 (A := e.W.toSubring) (A' := ⊤) (RingHom.id _) γ.two fun _ _ => trivial
  have h_step_47286 : ∀ ν, π ν ∈ 𝒢 := fun ν => aux_sym_5566.aux_lem_7219 (A := ⊤) (aux_sym_5566.aux_mem_lem_1549 ν (u := e.ϖ) trivial trivial)
  have h_step_55577 : ∀ x ∈ 𝒦, ∃ y, auxDef_3608 e.H Λ y.1 ∧ ι y = x := fun x => aux_eq_lem_7060 (A' := e.W.toSubring) hι h_step_10282.toAuxStruct77 fun a h => ⟨⟨a, h⟩, rfl⟩
  have aux_sym_7898 : ∀ h, e.aux_sym_7894 Λ e.μ b h → ∃ h' ∈ 𝒢, ∃ k ∈ 𝒦, ∃ j ∈ 𝒦, h'.1 = h ∧ (h' * (k * π e.μ * σ j) * (σ h')⁻¹).1 = b := by
    rintro h ⟨a, k, aux_sym_5336, j, aux_sym_7167, E⟩
    obtain ⟨h, rfl⟩ := (γ.aux_lem_22736 a).1
    obtain ⟨k, rfl⟩ := (γ.aux_lem_22736 aux_sym_5336).1
    obtain ⟨j, rfl⟩ := (γ.aux_lem_22736 aux_sym_7167).1
    obtain ⟨j, rfl⟩ := sj j
    exact ⟨h, a, k, aux_sym_5336, j, (aux_sym_9204 j).1 aux_sym_7167, rfl, aux_eq_lem_5293 E⟩
  have wf : ∀ b ∈ 𝒢, ∀ h G, e.aux_sym_7879 Λ b.1 h G → ∃ h' ∈ 𝒢, ∃ g, h'.1 = h ∧ G = aux_sym_2935 p e.H e.μ e.W * g.1 ∧ ι g ∈ 𝒦 ∧
      h'⁻¹ * b * σ h' = (ι g)⁻¹ * π e.μ := by
    rintro b aux_sym_8407 h _ ⟨a, ⟨g, g1, rfl⟩, E⟩
    obtain ⟨h, rfl⟩ := (γ.aux_lem_22736 a).1
    obtain ⟨g, rfl⟩ := g1.1.1
    replace E : h⁻¹ * b * σ h = (ι g)⁻¹ * π e.μ := (aux_iff_lem_958 (aux_eq_lem_6482 e) p0 b h g).1 E
    have : ι g ∈ 𝒢 := by
      convert mul_mem (h_step_47286 e.μ) (inv_mem (mul_mem (mul_mem (𝒢.inv_mem a) aux_sym_8407) (aux_sym_6872 _ a))) using 1
      rw [E]; group
    exact ⟨h, a, g, rfl, rfl, (h1 Λ _ e.W (ok _ (by omega)) _ this).1 fun i j => (g.1 i j).2, E⟩
  refine ⟨fun h a => ?_, fun h G a aux_sym_8407 => ?_, fun N h h' G₀ G₀' a w w' sz => ?_⟩
  · obtain ⟨h, a', k, aux_sym_5336, j, aux_sym_7167, rfl, rfl⟩ := aux_sym_7898 h a
    obtain ⟨g, g1, E⟩ := h_step_55577 _ (inv_mem (mul_mem aux_sym_7167 aux_sym_5336))
    refine ⟨j⁻¹.1, 𝒦.inv_mem aux_sym_7167, _, 𝒢.mul_mem a' (aux_sym_3208 _ (inv_mem aux_sym_7167)), ⟨_, g1, rfl⟩, (aux_iff_lem_958 (σ := e.σ.toRingHom) (aux_eq_lem_6482 e) p0 _ (h * j⁻¹) g).2 ?_⟩
    show _ * σ _ = (ι g)⁻¹ * π e.μ
    rw [E, map_mul, map_inv]; group
  · obtain ⟨b, rfl⟩ := (γ.aux_lem_22736 aux_sym_8407).1
    obtain ⟨h, a', g, rfl, -, g1, E⟩ := wf b aux_sym_8407 h G a
    exact ⟨a', _, 𝒦.inv_mem g1, 1, one_mem _, by rw [mul_one, ← coe_units_inv]; exact congrArg Units.val E⟩
  obtain ⟨b, aux_sym_8407, rfl⟩ : ∃ b' ∈ 𝒢, b'.1 = b := let ⟨_, a, _, k, _, j, _, E⟩ := aux_sym_7898 h a
    ⟨_, mul_mem (mul_mem a (mul_mem (mul_mem (aux_sym_3208 _ k) (h_step_47286 _)) (aux_sym_6872 _ (aux_sym_3208 _ j)))) (inv_mem (aux_sym_6872 _ a)), E⟩
  obtain ⟨h, a1, g, rfl, rfl, g1, E⟩ := wf b aux_sym_8407 _ _ w
  obtain ⟨h', a2, g', rfl, rfl, g2, E'⟩ := wf b aux_sym_8407 _ _ w'
  have a3 := mul_mem (inv_mem a1) a2
  rw [← coe_units_inv] at sz
  obtain ⟨γ₀, hγ, up⟩ := aux_lem_30840 (p := p) (N := N) hι h_step_10282.aux_sym_9261 (aux_lem_22736 γ a3) (γ' := of fun i j => ⟨_, sz i j⟩) rfl
  have aux_sym_10280 : (h⁻¹ * h')⁻¹ * ((ι g)⁻¹ * π e.μ) * σ (h⁻¹ * h') = (ι g')⁻¹ * π e.μ := by rw [← E, ← E', map_mul, map_inv]; group
  obtain ⟨ν, ⟨-, k₁, aux_sym_5336, k₂, aux_sym_5555, aux_sym_5432⟩, -⟩ := h2 Λ _ e.W e.ϖ aux_sym_3308 (ok _ (by omega)) _ a3
  obtain ⟨k₁, rfl⟩ := (γ.aux_lem_22736 aux_sym_5336).1
  obtain ⟨k₂, rfl⟩ := (γ.aux_lem_22736 aux_sym_5555).1
  replace aux_sym_5432 : h⁻¹ * h' = k₁ * π ν * k₂ := Units.ext aux_sym_5432
  obtain ⟨μ', k₀, k, j, -, m₀, mk, aux_sym_4182, E2⟩ := h3 Λ _ e.W e.ϖ aux_sym_3308 (ok _ (by omega)) e.μ ν (k₁⁻¹ * ((ι g)⁻¹ * π e.μ) * σ k₁).1 (aux_sym_9586 e.toAuxStruct242)
    ⟨_, 𝒦.mul_mem (𝒦.inv_mem aux_sym_5336) (inv_mem g1), _, (aux_sym_9204 _).2 aux_sym_5336, congrArg Units.val (show _ = k₁⁻¹ * (ι g)⁻¹ * π e.μ * σ k₁ by group)⟩
    ⟨_, 𝒦.mul_mem aux_sym_5555 (inv_mem g2), _, 𝒦.inv_mem ((aux_sym_9204 _).2 aux_sym_5555), congrArg Units.val
      (show (π ν)⁻¹ * (k₁⁻¹ * ((ι g)⁻¹ * π e.μ) * σ k₁) * π ν = k₂ * (ι g')⁻¹ * π e.μ * (σ k₂)⁻¹ by
        rw [mul_assoc k₂, ← aux_sym_10280, aux_sym_5432, map_mul, map_mul, h_step_33640]; group)⟩
  obtain ⟨k₀, rfl⟩ := (γ.aux_lem_22736 m₀.1).1
  obtain ⟨k, rfl⟩ := (γ.aux_lem_22736 mk.1).1
  obtain ⟨j, rfl⟩ := (γ.aux_lem_22736 aux_sym_4182.1).1
  obtain ⟨k, rfl⟩ := sj k
  obtain ⟨j, rfl⟩ := sj j
  have aux_sym_1211 : ∀ ν x, AuxNs2424.auxDef_8242 e.H Λ e.W.toSubring e.ϖ ν (σ x).1 → x ∈ 𝒦 ∧ (π ν)⁻¹ * x * π ν ∈ 𝒦 := fun ν x a =>
    ⟨(aux_sym_9204 _).1 a.1, (aux_sym_9204 _).1 (by rw [map_mul, map_mul, map_inv, h_step_33640]; exact a.2)⟩
  have aux_sym_1771 : ∀ ν x, x ∈ 𝒦 ∧ (π ν)⁻¹ * x * π ν ∈ 𝒦 → ∃ U : (aux_sym_5046 e.s.N e.K[X])ˣ, AuxNs6498 aux_sym_10046 U.1 ∧ aux_sym_2578 (evalRingHom 0) U = x ∧
      aux_sym_2578 (evalRingHom 1) U ∈ AuxNs891 e.K e.s.N ∧ U ∈ ℒ ∧ (aux_sym_2578 C (π ν))⁻¹ * U * aux_sym_2578 C (π ν) ∈ ℒ := fun ν x a => by
    obtain ⟨U, u1, aux_sym_8753, aux_sym_10939, u4, h_step_45198⟩ := h4 Λ _ e.W e.ϖ aux_sym_3308.2.1 (ok _ (by omega)) ν x.1 a
    obtain ⟨U, rfl⟩ := (h_step_45114.aux_lem_22736 u4).1
    exact ⟨U, u1, Units.ext aux_sym_8753, aux_sym_5566.aux_eq_lem_6182 aux_sym_10939, u4, by rw [eq_of_ring_hom_lem_343]; exact h_step_45198⟩
  replace m₀ : k₀ ∈ 𝒦 ∧ (π ν)⁻¹ * k₀ * π ν ∈ 𝒦 := m₀
  replace mk := aux_sym_1211 _ _ mk
  replace aux_sym_4182 := aux_sym_1211 _ _ aux_sym_4182
  obtain ⟨U, u1, aux_sym_8753, aux_sym_10939, u4⟩ := aux_sym_1771 ν (j * k₀)⁻¹ ⟨inv_mem (mul_mem aux_sym_4182.1 m₀.1), by convert inv_mem (mul_mem aux_sym_4182.2 m₀.2) using 1; group⟩
  obtain ⟨V, v1, v2, v3, aux_sym_5719⟩ := aux_sym_1771 _ _ mk
  have h_step_3809 : ∀ ν μ, π (ν + μ) = π ν * π μ := fun ν μ => aux_eq_lem_13139 ν μ _
  rw [h_step_3809] at mk aux_sym_5719
  obtain ⟨α, α', β, β', G, G', aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922, h_step_35026, aux_sym_1366, h_step_5413⟩ := aux_sym_216 hι hσ hp (fun i => e.H.wt i ⬝ᵥ e.μ = 1)
    (u := fun i => (p : e.W) ^ (1 - e.H.wt i ⬝ᵥ e.μ).toNat) (fun i (t : _ = _) => by simp [t])
    (fun i (t : ¬ _ = _) => mt (isUnit_pow_iff (by have := abs_le.1 (aux_sym_9586 e.toAuxStruct242 i); omega)).1 hp) (aux_eq_lem_6482 e) (eq_of_ring_hom_lem_39 r.aux_sym_9569.1.2.2.1 r.aux_sym_9569.1.2.2.2)
    (auxDef_3608 e.H Λ) 𝒦 (AuxNs891 e.K e.s.N) ℒ (fun x a => (h_step_55577 x a).imp fun _ a => a.2)
    (fun x a => (aux_eq_lem_7060 (φ := mapRingHom e.W.subtype) (A' := (mapRingHom e.W.subtype).range) (Polynomial.map_injective _ hι)
      (h_step_10282.map C).toAuxStruct77 (fun _ a => a) a).imp fun _ a => ⟨of_ring_hom_lem_48 a.1 _, a.2⟩) (fun _ a => a)
    (fun x => aux_sym_5801 (A := e.W.toSubring) (A' := (mapRingHom e.W.subtype).range) C γ.two fun a h => ⟨C ⟨a, h⟩, map_C _⟩)
    (fun x => aux_sym_5801 (A := (mapRingHom e.W.subtype).range) (A' := e.W.toSubring) (evalRingHom 1) h_step_45114.two
      (by rintro _ ⟨q, rfl⟩; exact Eq.mpr (congrArg (· ∈ e.W.toSubring) (eval_one_map e.W.subtype q)) (q.eval 1).2)) aux_sym_9204 aux_sym_6182
    hγ ⟨h_step_33640 _, h_step_33640 _, h_step_33640 _⟩ (by rw [← h_step_3809, add_comm, h_step_3809]) ⟨g1, aux_sym_5336, aux_sym_5555⟩ m₀ mk aux_sym_4182 u4 aux_sym_5719 ⟨⟨_, rfl⟩, ⟨_, rfl⟩, aux_sym_10939, v3⟩ aux_sym_5432 aux_sym_10280 (Units.ext E2) aux_sym_8753 v2 u1 v1
    (eq_of_ring_hom_lem_222 (p := p) (H := e.H) (μ := e.μ) (MvPowerSeries.C : e.W →+* aux_sym_4890 1 e.W))
  refine ⟨G, G', _, ⟨_, _, γ₀, w, w', ?_, ⟨⟨w.2.1, w'.2.1⟩, up, aux_lem_31359 hι hσ (aux_eq_lem_6482 e) hγ (by simp) aux_sym_10280⟩,
    ⟨_, α, α', β, β', rfl, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, rfl⟩, aux_sym_3922, h_step_35026⟩, fun i j => aux_iff_lem_1498.1 ((aux_sym_1366 i j).mono ?_), fun i j => aux_iff_lem_1498.1 ((h_step_5413 i j).mono (by omega))⟩
  · rw [hγ, mul_smul_comm, ← Units.val_mul, _root_.mul_inv_rev, mul_inv_cancel_left, inv_inv]
  · rw [add_mul, add_mul (_ * aux_sym_10046)]
    exact le_add_left (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pp.pos) _)
end aux_sym_6671.aux_sym_4504.aux_sym_3159
