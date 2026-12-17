import Proofs.MvPolynomial.MvpolyMatrixRingHom46
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealLocalRing6
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.N
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 aux_sym_4504.K
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 Over)
open MvPolynomial (eval₂Hom)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L L' L'' d : ℕ} {a : aux_sym_9729 e L} {b : aux_sym_9729 e L'} {c : aux_sym_9729 e L''}
  {α β : aux_sym_5046 D.n ℚ} {T : aux_sym_1547 e} (κ : X.AuxStruct224 e)
include κ
variable (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 L') {η g} (o : Over a b η g β)
include ha hb o
omit κ ha hb o
theorem aux_lem_24738 (aux_sym_7314 : auxDef_6781) (aux_sym_10091 : aux_sym_8415) (e1 : auxDef_12116) (aux_sym_7858 : mvpolyDetRingHomDef) : mvpolyRingHomCoprimeDef_2 := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( (aux_lem_14530 aux_sym_7314).mono fun {D _ p _} e κ M aux_sym_3979 a ha M' cM' b hb => by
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
    exact ((DFunLike.congr_fun k₃ _).trans (congrArg (π.comp y₂) (h_step_654.1 i))).symm)
end aux_sym_6671.aux_sym_6390.N
