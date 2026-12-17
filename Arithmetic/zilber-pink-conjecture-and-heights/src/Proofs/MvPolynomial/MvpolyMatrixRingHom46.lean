import Proofs.Matrix.MatrixIdealLocalRing4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.N
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 aux_sym_4504.K
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 Over)
open MvPolynomial (eval₂Hom)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L L' L'' d : ℕ} {a : aux_sym_9729 e L} {b : aux_sym_9729 e L'} {c : aux_sym_9729 e L''}
  {α β : aux_sym_5046 D.n ℚ} {T : aux_sym_1547 e} (κ : X.AuxStruct224 e)
include κ

theorem aux_lem_21239 (ha : a ∈ e.𝒜 L) (l : 3 ∣ L) {η g θ h} (o : Over c a η g α) (o' : Over a b θ h β) :
    Over c b (η.comp θ) (GeneralLinearGroup.map η h * g) (β * α) := by
  obtain ⟨φ, u⟩ := aux_sym_10933.aux_exists_lem_184 e ha
  rw [AuxNs6498.Over, show (GeneralLinearGroup.map η h * g).1 = h.1.map η * g.1 from rfl]
  refine ⟨fun i => ?_, (X.aux_iff_lem_1719 e.toAuxStruct242).2 (aux_sym_3805 (aux_decl_667 (X.aux_lem_21437 o') η) (X.aux_lem_21437 o)), fun x => (one_smul _ _).trans
    (e.hH.2.1 ▸ (aux_lem_31527 (of_ring_hom_lem_48 (X.aux_lem_6248 o') η) (X.aux_lem_6248 o)).1.2 x), fun x y E h => ?_⟩
  · have := aux_sym_6671.aux_sym_6522.aux_lem_4758 (X.aux_lem_28487 o (.id _) φ i) (of_ring_hom_lem_64 (aux_sym_10933.aux_lem_7800 e ha u) o' ⟨c.aux_sym_6746, c.aux_sym_7045⟩ η φ (.id _) (c.d i))
    rw [← e.hH.2.1, ← X.aux_decl_322 (a := c) i]
    exact this
  · obtain ⟨F, F', u, u', v⟩ := o.2.2.2 x y E h
    obtain ⟨F'', w, w'⟩ := X.aux_eq_lem_2389 κ.aux_lem_226 l o' u'
    rw [Nat.cast_one, one_smul] at v
    refine ⟨F, F'', u, aux_lem_12298 β α y ▸ w, ?_⟩
    rw [Nat.cast_one, one_smul, aux_eq_lem_12289, ← Matrix.mul_assoc, w', Matrix.mul_assoc, v, ← Matrix.mul_assoc]
    exact congrArg (· * F) (Matrix.map_mul (f := e.w.V.subtype.comp x)).symm
theorem aux_sym_5928 {M N : ℕ} {b : aux_sym_9729 e (3 * M)} (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 _) (aux_sym_3979 : M.Coprime p) (cd : d.Coprime p) (h : aux_sym_10430 D D d β)
    (cN : N.Coprime p) (l : L ∣ 3 * N) (l' : M * d ^ 2 ∣ N) {ξ aux_sym_444 y E E'} (o : a.aux_sym_7508 (e.ι.comp ξ) y E) (o' : b.aux_sym_7508 aux_sym_444 (aux_sym_79 β y) E') :
    ∃ c ∈ e.𝒜 (3 * N), ∃ η g η' g', ∃ ζ : c.R →+* e.W, ∃ E₁, Over c a η g 1 ∧ Over c b η' g' β ∧ ζ.comp η = ξ ∧
      (e.ι.comp ζ).comp η' = aux_sym_444 ∧ c.aux_sym_7508 (e.ι.comp ζ) y E₁ := by
  obtain ⟨b₁, m₁, x₁, η₁, g₁, ⟨_, u₁⟩, rfl, o₁⟩ := e.fld_1150.aux_sym_6318 M d β y b hb aux_sym_444 E' aux_sym_3979 cd h (X.aux_sym_778 o) o'
  obtain ⟨b₂, m₂, x₂, η₂, g₂, ⟨_, aux_sym_2424⟩, rfl, o₂⟩ := e.fld_1150.up _ N (mul_assoc 3 M _ ▸ mul_dvd_mul_left 3 l') cN b₁ m₁ _ y _ u₁
  obtain ⟨a₂, m₃, x₃, η₃, g₃, ⟨_, u₃⟩, t, aux_sym_2174⟩ := e.fld_1150.up _ N l cN a ha _ y _ o
  obtain ⟨c, m, η, η', g, g', ζ, v, v', rfl, rfl, E₁, u⟩ := e.fld_1150.meet _ a₂ m₃ b₂ m₂ _ _ y _ _ u₃ aux_sym_2424
  have v := aux_lem_21239 κ m₃ (dvd_mul_right _ _) v aux_sym_2174
  have v' := aux_lem_21239 κ m₂ (dvd_mul_right _ _) v' (aux_lem_21239 κ m₁ ((dvd_mul_right _ _).mul_right _) o₂ o₁)
  simp only [mul_one] at v v'
  obtain ⟨ζ, rfl⟩ := κ.aux_eq_lem_8575 m ha v t
  exact ⟨c, m, _, _, _, _, ζ, E₁, v, v', RingHom.ext fun f => aux_injective_lem_273 _ (DFunLike.congr_fun t f), rfl, u⟩
variable (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 L') {η g} (o : Over a b η g β)
include ha hb o
theorem aux_lem_3667 : AuxNs2954 p η := aux_decl_943 ⟨a.aux_sym_6746, a.aux_sym_7045⟩ a.aux_sym_4369 ⟨b.aux_sym_6746, b.aux_sym_7045⟩ b.aux_sym_4369 a.dt (κ.aux_sym_211 ha hb o)
theorem eval_of_ring_hom_lem_3 (aux_sym_7858 : mvpolyDetRingHomDef) {x : a.R →+* T.S} {f : _ → a.R} (t : ∀ i, x (f i) = T.t i) : AuxNs2954 p (eval₂Hom T.j fun i => x (η (b.t i))) := by
  obtain ⟨-, δ, d1, -, d3⟩ := aux_sym_7858 p _ _ T (aux_sym_8840 κ.aux_sym_7314 _)
  have k : ∀ f : Fin e.s.m → a.R, (of fun i l => δ i (x (f l))) = (of fun i l => δ i (x (a.t l))) * x.mapMatrix (of fun j l => a.d j (f l)) :=
    fun f => Matrix.ext fun i l => (aux_sym_1457 ha T.pad.2.toIsHausdorff x _ _).trans (by simp [Matrix.mul_apply])
  refine d3 _ ?_
  rw [k, det_mul, ← x.map_det]
  exact (isUnit_det_of_right_inverse ((k f).symm.trans (Matrix.ext fun i l => (congrArg _ (t l)).trans ((d1 i).2 l)))).mul
    ((κ.aux_sym_211 ha hb o).map x)
omit κ ha hb o

theorem aux_decl_369 (aux_sym_7314 : auxDef_6781) (aux_sym_10091 : aux_sym_8415) (e1 : auxDef_12116) (aux_sym_7858 : mvpolyDetRingHomDef) : auxDef_5261 := (aux_decl_203 aux_sym_7314).mono fun {D _ p _} e κ M aux_sym_3979 a ha M' cM' b hb => by
  have w := aux_sym_8840 aux_sym_7314 e.toLoc
  refine ⟨fun η g β U x ⟨d, cd, h⟩ o nb => ⟨aux_lem_3667 κ ha hb o, (of_ring_hom_lem_48 (X.aux_lem_6248 o) x).1, aux_decl_667 (X.aux_lem_21437 o) x,
    (aux_sym_10933.aux_exists_lem_184 e ha).elim fun _ l => of_ring_hom_lem_64 (aux_sym_10933.aux_lem_7800 e ha l) o U.pad x,
    fun B _ φ z G G' P l u v => κ.aux_lem_32046 ha P l hb cd h o u v, fun z j => ?_⟩,
    fun β U V x x' y E E' z s z' s' ⟨d, cd, h⟩ nb h_step_654 u u' M₀ c₀ => ?_⟩
  · obtain ⟨y, E, u⟩ := nb.2 z j
    obtain ⟨E', u', v⟩ := X.aux_eq_lem_2389 κ.aux_lem_226 (dvd_mul_right _ _) o u
    exact ⟨y, E, E', u, u', v⟩
  have cN := (aux_sym_3979.mul_left c₀).mul_left (cM'.mul_left (cd.pow_left 2))
  obtain ⟨c, m, η, g, η', g', ζ, E₁, o, o', t, t', v⟩ := aux_sym_5928 κ (ξ := z.comp x) ha hb cM' cd h cN
    (mul_dvd_mul_left 3 ((dvd_mul_right _ _).mul_right _)) (dvd_mul_left _ _) u u'
  obtain ⟨B, y₀, aux_sym_6810, q⟩ := aux_sym_151 (W := e.W) aux_sym_10091 w.1 ⟨b.aux_sym_6746, b.aux_sym_7045⟩ b.aux_sym_4369
  obtain ⟨π₀, ⟨rfl, j₀⟩, -⟩ := q _ V.j x' V.pad.2
  obtain ⟨B₁, _, i₁, y₁, P₁, f₁, k₁, r₁⟩ := aux_sym_10091 p _ _ U.S η w.1 ⟨c.aux_sym_6746, c.aux_sym_7045⟩ (aux_lem_3667 κ m ha o) x U.pad.1
  obtain ⟨w₁, ⟨rfl, rfl⟩, -⟩ := r₁ _ z ζ w.2.1.2 t
  obtain ⟨π₁, ⟨k, j₁⟩, -⟩ := q _ (i₁.comp U.j) (y₁.comp η') P₁.2
  obtain ⟨B₂, _, i₂, y₂, P₂, f₂, k₂, r₂⟩ := aux_sym_10091 p _ _ B₁ π₀ w.1 V.pad ((aux_sym_7858 p _ _ B w).1 V π₀
    ⟨j₀, fun i => (congrArg π₀ (aux_sym_6810 i)).symm.trans (h_step_654.1 i)⟩) π₁ P₁.1
  obtain ⟨w₂, ⟨rfl, rfl⟩, -⟩ := r₂ _ w₁ z' w.2.1.2 ((q _ (.id _) ((z'.comp π₀).comp y₀) w.2.1.2).unique ⟨rfl, (congrArg z'.comp j₀).trans s'⟩
    ⟨(congrArg w₁.comp k).trans (RingHom.ext fun f => aux_injective_lem_273 _ (DFunLike.congr_fun t' f)), (congrArg w₁.comp j₁).trans s⟩)
  obtain ⟨T, π, w₃, hm, aux_sym_3558, rfl⟩ := aux_sym_158 (U := U.up _ P₂ (f₁.comp f₂)) w e1 w.2.1.2 w.2.2.1.isPrime w₂
  have k₁ := congrArg (π.comp i₂).comp k₁
  have k₃ := (congrArg (π.comp i₂).comp k).symm.trans (congrArg (fun f => (π.comp f).comp y₀) k₂).symm
  have t : ∀ i, (π.comp i₂).comp y₁ (η (a.t i)) = T.t i := fun i =>
    (DFunLike.congr_fun k₁ _).trans ((congrArg (π.comp (i₂.comp i₁)) (nb.1 i)).trans (hm.2 i))
  refine ⟨_, cN, (dvd_mul_left _ _).mul_right _, c, m, η, g, η', g', E₁, T, π.comp (i₂.comp i₁), π.comp y₂, (π.comp i₂).comp y₁, w₃,
    (hm.aux_sym_4775 w₃).symm.trans s, o, o', hm, aux_sym_3558, ?_, ?_, eval_of_ring_hom_lem_3 κ m m X.aux_lem_11220 aux_sym_7858 t, k₁, k₃, rfl, rfl, v⟩
  · exact (congrArg (π.comp y₂).comp j₀).symm.trans ((congrArg (fun f => (π.comp f).comp B.j) k₂).trans
      ((congrArg (π.comp i₂).comp j₁).trans hm.1))
  · convert eval_of_ring_hom_lem_3 κ m hb o' aux_sym_7858 t using 3 with i
    exact ((DFunLike.congr_fun k₃ _).trans (congrArg (π.comp y₂) (h_step_654.1 i))).symm

end aux_sym_6671.aux_sym_6390.N
