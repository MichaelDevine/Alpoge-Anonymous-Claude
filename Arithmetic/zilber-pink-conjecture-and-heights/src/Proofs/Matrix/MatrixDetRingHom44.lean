import Proofs.Valuation.ValuationMatrixDet10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Matrix Finset AuxStruct54 aux_sym_6671.L Complex
open AuxNs6498 (Frame AuxStruct121 Over aux_sym_10430 aux_sym_79 aux_decl_38)
open aux_sym_4504 (aux_sym_6649 AuxNs3051 AuxStruct153)

variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] (e : aux_sym_6649 D C p) {R : Type} [CommRing R] {M M' M'' d : ℕ} {y : aux_sym_3583 D.n ℝ}
abbrev aux_sym_822 (x : R →+* e.w.V) : R →+* ℂ := e.w.V.subtype.comp x
abbrev aux_sym_178 : ℂ →+* ℂ := e.v.σ.toRingHom
def AuxStruct77 (k : aux_sym_5046 e.s.N ℂ) : Prop := aux_sym_6440 e.s.w k ∧ aux_sym_8743 e.v k ∧ ∃ k', aux_sym_8743 e.v k' ∧ k' * k = 1
def aux_sym_3673 (a : AuxStruct121 e.w C e.s M) (x : a.R →+* e.w.V) : aux_sym_5046 e.s.m ℂ := (of fun i j => a.A i (e.s.low j).1).map (aux_sym_822 e x)
def aux_sym_1681 (a : AuxStruct121 e.w C e.s M) (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R) : aux_sym_5046 e.s.m ℂ := (of fun i j => a.d i (f j)).map (aux_sym_822 e x)
structure aux_sym_6599 (a : AuxStruct121 e.w C e.s M) (b : AuxStruct121 e.w C e.s M') (x : a.R →+* e.w.V) (η : b.R →+* a.R) (k : aux_sym_5046 e.s.N ℂ) : Prop where
  aux_sym_1573 : AuxStruct77 e k
  aux_sym_7980 : aux_sym_1681 e a x (fun j => η (b.t j)) * aux_sym_3673 e b (x.comp η) = aux_sym_3673 e a x * (aux_sym_7739 e.s.low k)ᵀ
  fr : ∀ ξ G G', e.ι.comp ξ = x → AuxNs3051 e a e.ringHomDef_149 ξ G → AuxNs3051 e b e.ringHomDef_149 (ξ.comp η) G' →
    G'.map (aux_sym_822 e e.ι) * k = k.map (aux_sym_178 e) * G.map (aux_sym_822 e e.ι)
variable {e} {a : AuxStruct121 e.w C e.s M} {b : AuxStruct121 e.w C e.s M'} {c : AuxStruct121 e.w C e.s M''} {x : a.R →+* e.w.V} {η : b.R →+* a.R}
  {k k' : aux_sym_5046 e.s.N ℂ} {E E' : AuxStruct153 e} {α : aux_sym_5046 D.n ℚ}
theorem AuxStruct77.mul (h : AuxStruct77 e k) (h' : AuxStruct77 e k') : AuxStruct77 e (k * k') :=
  let ⟨u, i, l⟩ := h.2.2; let ⟨u', i', l'⟩ := h'.2.2
  ⟨h.1.mul h'.1, h.2.1.mul h'.2.1, u' * u, i'.mul i, by rw [mul_assoc, ← mul_assoc u, l, one_mul, l']⟩
theorem AuxStruct77.aux_decl_130 (h : AuxStruct77 e k) : ∃ u, AuxStruct77 e u ∧ u * k = 1 :=
  let ⟨u, i, l⟩ := h.2.2; ⟨u, ⟨h.1.aux_decl_130 l, i, k, h.2.1, mul_eq_one_comm.1 l⟩, l⟩
theorem AuxStruct77.aux_sym_7358 (h : AuxStruct77 e k) {j : Fin 3} {κ : Type} [Fintype κ] [DecidableEq κ] (q : κ ≃ {a // e.s.w a = j}) (l : ℂ) (z : κ → ℂ)
    (z0 : z ≠ 0) (s : aux_sym_7739 q k *ᵥ z = l • z) : e.v.ν l = 1 :=
  let ⟨u, g, i⟩ := h.aux_decl_130
  aux_sym_8743.aux_sym_303 (U := aux_sym_7739 q k) (U' := aux_sym_7739 q u) (fun _ _ => h.2.1 _ _) (fun _ _ => g.2.1 _ _)
    (by rw [← aux_sym_7797 q g.1 h.1, i, aux_lem_2259]) z0 s
theorem aux_lem_32239 (x : R →+* e.w.V) {g : aux_sym_5046 e.s.N R} (u : IsUnit g) (f : aux_sym_6440 e.s.w (g.map (aux_sym_822 e x))) : AuxStruct77 e (g.map (aux_sym_822 e x)) :=
  let ⟨g', i⟩ := u.exists_left_inv
  ⟨f, fun _ _ => (e.aux_sym_3482 _).1 (x _).2, g'.map (aux_sym_822 e x), fun _ _ => (e.aux_sym_3482 _).1 (x _).2,
    Matrix.map_mul.symm.trans (i ▸ Matrix.map_one _ (map_zero _) (map_one _))⟩
theorem aux_mem_lem_277 (o : a.aux_sym_7508 x y E) : y ∈ D.X := (a.fr x y E o).1.choose_spec.1
theorem aux_lem_7875 : aux_sym_79 (D' := D) 1 y = y := (congrArg (· *ᵥ y) aux_eq_lem_4667).trans (one_mulVec y)
theorem aux_lem_15571 (o : a.aux_sym_7508 x y E) : a.aux_sym_7508 x (aux_sym_79 (D' := D) 1 y) E := (congrArg (a.aux_sym_7508 x · E) aux_lem_7875).mpr o
theorem aux_lem_5485 (h : 0 < d) : aux_sym_10430 D D d 1 :=
  have o : D.Hom D 1 := ⟨fun x => by rw [one_mul, one_mulVec, mul_one], fun y h => (congrArg (· ∈ D.X) aux_lem_7875).mpr h⟩
  ⟨h, o, 1, o, mul_one _, mul_one _, fun i j => by constructor <;> simp only [one_apply] <;> split_ifs <;> simp⟩
theorem aux_eq_lem_8533 : aux_decl_38 (1 : aux_sym_5046 D.n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem det_of_ring_hom_complex_lem {f : Fin e.s.m → a.R} {z : b.R →+* e.w.V} {B : aux_sym_5046 e.s.m ℂ} (h : aux_sym_1681 e a x f * aux_sym_3673 e b z = aux_sym_3673 e a x * Bᵀ)
    (l : 1 ≤ e.v.ν B.det) : IsUnit (x (of fun i j => a.d i (f j)).det) := by
  have := congrArg (fun A => e.v.ν A.det) h
  simp only [det_mul, map_mul, det_transpose, aux_sym_1681, aux_sym_3673, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
  exact (aux_iff_lem_1959 e).2 ((one_le_mul_of_one_le_of_one_le ((aux_iff_lem_1959 e).1 (a.aux_sym_1211.map x)) l).trans (this.ge.trans
    (mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.aux_sym_3482 _).1 (z _).2))))
variable (H : aux_sym_10496 e)
include H
theorem aux_sym_1707 (m : a ∈ e.𝒜 M) (ξ : a.R →+* e.W) : ∃ G, AuxNs3051 e a e.ringHomDef_149 ξ G :=
  let ⟨φ, f⟩ := (H.ok M a m).1; let ⟨G, u⟩ := H.fb M a m φ f ξ; ⟨G, φ, f, u⟩
theorem aux_sym_1952 (m : 3 ∣ M) (o : a.aux_sym_7508 x y E) (o' : a.aux_sym_7508 x y E') : E' = E := by
  obtain ⟨γ, g, s, t⟩ := ((a.fr x y E o).2.2 y E').1 o'
  have w : D.aux_sym_179 ⊥ y = {y} := Set.ext fun z => ⟨fun h => sub_eq_zero.1 ((aux_lem_31391 (W := ⊥)).2 (fun _ h =>
    (congrArg aux_sym_8218 h).trans (funext fun _ => Rat.cast_zero)) h.2), fun h => (congrArg (· ∈ D.aux_sym_179 ⊥ y) h).mpr (aux_sym_122.aux_mem_lem_1481 (aux_mem_lem_277 o))⟩
  have := (H.c2 D ⊥ y γ ((Subgroup.closure_mono fun _ h => And.intro h.1 fun i j =>
    (Int.natCast_dvd_natCast.2 m).trans (h.2 i j) : D.aux_sym_5807 M ≤ D.aux_sym_5807 3) g)
    ⟨aux_sym_122.aux_lem_18342 (aux_mem_lem_277 o), fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, ← s])).2
  have k : aux_sym_5088 γ = 1 := ext_of_mulVec_single fun i => (this _ (aux_iff_lem_1823.2 fun x h => by
    rw [show x = 0 from h, aux_eq_zero_lem_1359, zero_mulVec])).trans (one_mulVec _).symm
  rw [← t, show γ.1.map (Int.cast : ℤ → ℂ) = aux_decl_38 (aux_sym_5088 γ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, k, aux_eq_lem_8533,
    Matrix.mul_one]
theorem aux_decl_340 (aux_sym_9440 : a ∈ e.𝒜 M) (aux_sym_9404 : b ∈ e.𝒜 M') (m : 3 ∣ M) (m' : 3 ∣ M') (cd : d.Coprime p) (hk : aux_sym_10430 D D d α)
    {g : GL (Fin e.s.N) a.R} (h : Over a b η g α) (o : a.aux_sym_7508 x y E) (o' : b.aux_sym_7508 (x.comp η) (aux_sym_79 α y) E') :
    ∃ k, aux_sym_6599 e a b x η k ∧ E' * aux_decl_38 α = k * E := by
  have fl : aux_sym_6440 e.s.w g.1 := h.2.1
  refine ⟨g.1.map (aux_sym_822 e x), ⟨aux_lem_32239 x g.isUnit (fl.map (map_zero _)), Matrix.ext fun i j => ?_, ?_⟩, ?_⟩
  · have u : ad e.s.L a.R (g.1 *ᵥ a.A i - ∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c)) = g.1.map (-a.d i) * g⁻¹.1 := by
      rw [Units.eq_mul_inv_iff_mul_eq, aux_sym_6328, sub_mul, ← h.1 i, ← h.2.2.1, one_smul, sub_add_cancel_right]; rfl
    have v : ∀ z, ad e.s.L ℂ (aux_sym_822 e x ∘ z) = (ad e.s.L a.R z).map (aux_sym_822 e x) := fun z => Matrix.ext fun i j => by
      simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp_apply]
    have := eq_zero_of_complex_lem_76 (a.fr x y E o).2.1 (aux_mem_lem_277 o) ((congrArg (aux_sym_6440 e.s.w) ((v _).trans (congrArg (Matrix.map · (aux_sym_822 e x)) u))).mpr
      (((fl.map (map_zero _)).mul (fl.aux_decl_130 g.inv_mul)).map (map_zero _))) (e.s.low j).2
    rw [Function.comp_apply, Pi.sub_apply, ← congrFun (aux_eq_lem_15620 e.s.low fl fun c l => absurd l (Fin.not_lt_zero _)) j, map_sub,
      sub_eq_zero] at this
    simp only [mulVec, dotProduct, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)
  · rintro ξ G _ rfl u ⟨φ, f, Y', t', rfl⟩
    obtain ⟨φ', f', s, w⟩ := e.fld_1150.nat M M' a aux_sym_9440 b aux_sym_9404 η g α d cd hk h φ f
    obtain ⟨Y, t, rfl⟩ := (H.ok M a aux_sym_9440).2 φ' f' ξ G u
    have z := H.nat M M' a aux_sym_9440 b aux_sym_9404 φ' φ η g.1 f' f h.1 _ _ Y Y' t
      ((congrArg (fun q => aux_sym_4504.aux_sym_6522 e.H (e.aux_sym_78 b φ) (aux_sym_5994 e) (ξ.comp q) (e.ringHomDef_149.comp (ξ.comp η)) Y') s).mpr t')
    have w' : (e.Φ b φ).map (ξ.comp η) * g.1.map ξ = g.1.map (ξ.comp φ') * (e.Φ a φ').map ξ :=
      (Matrix.map_mul (L := (e.Φ b φ).map η) (M := g.1) (f := ξ)).symm.trans ((congrArg (Matrix.map · ξ) w).trans
        (Matrix.map_mul (L := g.1.map φ') (M := e.Φ a φ') (f := ξ)))
    have r : Y' * (e.Φ b φ).map (ξ.comp η) * g.1.map ξ = g.1.map (e.ringHomDef_149.comp ξ) * (Y * (e.Φ a φ').map ξ) := by
      rw [mul_assoc, w', ← mul_assoc, ← mul_assoc]; exact congrArg (· * _) z
    replace r := congrArg (aux_sym_822 e e.ι).mapMatrix r
    rw [map_mul, map_mul _ (g.1.map _)] at r
    exact r.trans (congrArg (· * _) (Matrix.ext fun i j => e.hK.1 (ξ (g.1 i j))))
  · obtain ⟨E₁, E₂, u, u', w⟩ := h.2.2.2 x y E o
    rw [aux_sym_1952 H m o u, aux_sym_1952 H m' o' u', Nat.cast_one, one_smul] at w
    exact w
theorem aux_sym_6599.comp (aux_sym_9404 : b ∈ e.𝒜 M') {θ : c.R →+* b.R} (h : aux_sym_6599 e a b x η k) (h' : aux_sym_6599 e b c (x.comp η) θ k') :
    aux_sym_6599 e a c x (η.comp θ) (k' * k) := by
  refine ⟨h'.aux_sym_1573.mul h.aux_sym_1573, ?_, fun ξ G G' s u u' => ?_⟩
  · rw [aux_sym_7797 _ h'.aux_sym_1573.1 h.aux_sym_1573.1, transpose_mul, ← mul_assoc, ← h.aux_sym_7980, mul_assoc, ← h'.aux_sym_7980, ← mul_assoc]
    refine congrArg (· * _) (Matrix.ext fun i j => (congrArg (aux_sym_822 e x) (aux_decl_49 (H.aux_sym_9957 p _ _ b.t ⟨b.aux_sym_6746, b.aux_sym_7045⟩ b.aux_sym_4369) b.dt a.aux_sym_6746
      a.aux_sym_7045.toIsHausdorff η (a.d i) (θ (c.t j)))).trans ?_)
    simp only [map_sum, map_mul]
    rfl
  · obtain ⟨G₁, u₁⟩ := aux_sym_1707 H aux_sym_9404 (ξ.comp η)
    rw [← mul_assoc, h'.fr _ G₁ G' (s ▸ rfl) u₁ u', mul_assoc, h.fr ξ G G₁ s u u₁, Matrix.map_mul, mul_assoc]
theorem aux_sym_105 {b b' : AuxStruct121 e.w C e.s 3} (aux_sym_9404 : b ∈ e.𝒜 3) (mb' : b' ∈ e.𝒜 3) (cd : d.Coprime p) (hk : aux_sym_10430 D D d α)
    {x : b.R →+* e.w.V} {x' : b'.R →+* e.w.V} (o : b.aux_sym_7508 x y E) (o' : b'.aux_sym_7508 x' (aux_sym_79 α y) E') : ∃ M, ∃ a ∈ e.𝒜 M, ∃ z η η' k k',
      RingHom.comp z η = x ∧ RingHom.comp z η' = x' ∧ aux_sym_6599 e a b z η k ∧ aux_sym_6599 e a b' z η' (k' * k) ∧ AuxStruct77 e k' ∧ E' * aux_decl_38 α = k' * E := by
  have h1 : aux_sym_10430 D D d 1 := aux_lem_5485 hk.1
  have m : 3 ∣ 3 * 1 * d ^ 2 := dvd_mul_right 3 _
  obtain ⟨a₀, m₀, x₀, h_step_565, g₀, ⟨E₀, h_step_41578⟩, rfl, v₀⟩ := e.fld_1150.aux_sym_6318 1 d 1 y b aux_sym_9404 x E p.coprime_one_left cd h1 (aux_mem_lem_277 o) (aux_lem_15571 o)
  obtain ⟨a₁, m₁, x₁, η₁, g₁, ⟨E₁, o₁⟩, rfl, v₁⟩ := e.fld_1150.aux_sym_6318 1 d α y b' mb' x' E' p.coprime_one_left cd hk (aux_mem_lem_277 o) o'
  obtain ⟨a, aux_sym_9440, aux_sym_10320, θ₁, f₀, f₁, z, w₀, w₁, rfl, rfl, F, q⟩ := e.fld_1150.meet _ a₀ m₀ a₁ m₁ _ _ y _ _ h_step_41578 o₁
  obtain ⟨k₀, r₀, s₀⟩ := aux_decl_340 H m₀ aux_sym_9404 m dvd_rfl cd h1 v₀ h_step_41578 (aux_lem_15571 o)
  obtain ⟨k₁, r₁, s₁⟩ := aux_decl_340 H m₁ mb' m dvd_rfl cd hk v₁ o₁ o'
  obtain ⟨l₀, t₀, u₀⟩ := aux_decl_340 H aux_sym_9440 m₀ m m cd h1 w₀ q (aux_lem_15571 h_step_41578)
  obtain ⟨l₁, t₁, u₁⟩ := aux_decl_340 H aux_sym_9440 m₁ m m cd h1 w₁ q (aux_lem_15571 o₁)
  rw [aux_eq_lem_8533, Matrix.mul_one] at s₀ u₀ u₁
  obtain ⟨u, g, i⟩ := (r₀.aux_sym_1573.mul t₀.aux_sym_1573).aux_decl_130
  refine ⟨_, a, aux_sym_9440, z, aux_sym_10320.comp h_step_565, θ₁.comp η₁, _, k₁ * l₁ * u, rfl, rfl, t₀.comp H m₀ r₀, ?_, (r₁.aux_sym_1573.mul t₁.aux_sym_1573).mul g, ?_⟩
  · rw [mul_assoc (k₁ * l₁), i, mul_one (k₁ * l₁)]; exact t₁.comp H m₁ r₁
  · rw [s₁, s₀, u₀, u₁, ← Matrix.mul_assoc k₀, ← Matrix.mul_assoc _ (k₀ * l₀), mul_assoc (k₁ * l₁), i, mul_one (k₁ * l₁),
      Matrix.mul_assoc]

end aux_sym_6671.AuxNs5964
