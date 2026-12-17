import Proofs.Matrix.MatrixDetFinrankEq20
import Proofs.General.AuxLemmas1660

set_option autoImplicit false
noncomputable section
namespace aux_sym_2281.AuxNs2912
open Matrix Complex AuxNs383 AuxNs383.AuxNs4960 aux_sym_2281.B
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 Lie aux_sym_6975 aux_sym_47 den auxDef_6068 aux_sym_108 aux_sym_5808 aux_sym_822 toR aux_sym_345 aux_sym_7570 aux_sym_5355 aux_sym_4713 aux_sym_19 aux_sym_2941 AuxNs382 AuxNs459 aux_sym_6390 aux_sym_1764 aux_sym_9137 aux_sym_5787 aux_sym_179)
open aux_sym_6671 (MatrixSumStruct ad aux_sym_9261 aux_sym_8060 aux_sym_94 aux_sym_3558 aux_sym_2504 AuxNs564 auxDef_4889 AuxNs326)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixSumStruct n} {J₀ : Fin n → ℝ}

theorem aux_lem_12893 (l1 : AuxNs382) : auxDef_13864 := by
  intro aux_sym_1335 main bas pt aux_sym_1139 aux_sym_7649 nu aux_sym_1125 aux_sym_8860 aux_sym_2028 n L J₀ Γ h ⟨g, m, ⟨c⟩⟩ ar
  obtain ⟨h_step_51992, aux_sym_543, hd, -⟩ := bas g n m L J₀ c h
  replace pt := pt g n m L J₀ c h
  obtain ⟨B, T, d, aux_sym_8407, t1, d1, aux_sym_6691⟩ := aux_sym_7649 g n m L J₀ c h
  replace aux_sym_6691 : ∀ τ x, c.aux_sym_9773 τ x → AuxNs564 L J₀ x (B τ) ∧
      (of (B c.τ₀))ᴴ * aux_sym_9261 L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * aux_sym_9261 L ℂ * of (B c.τ₀) ∧ ∀ F, AuxNs564 L J₀ x F → of (T F) = τ ∧
        ∃ u : Matrix (Fin (aux_sym_3558 L J₀)) (Fin (aux_sym_3558 L J₀)) ℂ, u.det ≠ 0 ∧ of F = of (B τ) * u ∧ d F = u.det := aux_sym_6691
  obtain ⟨s1, s2, aux_sym_7098⟩ := aux_sym_2028 g n m L J₀ c h
  choose! φ hφ using aux_sym_1139 g n m L J₀ c h
  have aux_sym_1524 := fun γ : Γ => ar.1 γ.1 γ.2
  have aux_sym_1952 : ∀ {τ τ' x}, c.aux_sym_9773 τ x → c.aux_sym_9773 τ' x → τ = τ' := fun a b => (l1 g).2.1 a.1.1 b.1.1 (a.2.trans b.2.symm)
  have h_step_20730 : ∀ {τ x x'}, c.aux_sym_9773 τ x → c.aux_sym_9773 τ x' → x = x' := fun a b => aux_injective_lem_323 c (a.2.symm.trans b.2)
  have aux_sym_4684 : ∀ {τ x} {u : Matrix (Fin (aux_sym_3558 L J₀)) (Fin (aux_sym_3558 L J₀)) ℂ}, c.aux_sym_9773 τ x → ∀ F : aux_sym_2504 L J₀, u.det ≠ 0 → of F = of (B τ) * u → of (T F) = τ ∧ d F = u.det :=
    fun {τ x u} o F hu e => by
      obtain ⟨a, v, -, v2, v3⟩ := (aux_sym_6691 τ x o).2.2 F ((show F = (of (B τ) * u :) from e) ▸ of_matrix_det_lem_8 (aux_sym_6691 τ x o).1 hu)
      exact ⟨a, by rw [v3, aux_lem_114 (aux_sym_6691 τ x o).1.2.2 (v2.symm.trans e)]⟩
  obtain ⟨a, j, ha, hj, aux_sym_5811⟩ : ∃ (a : Γ → aux_sym_3628 g → aux_sym_3628 g) (j : Γ → aux_sym_3628 g → ℂ), c.AuxStruct247 a ∧
      (∀ γ, ∀ τ ∈ aux_sym_108 c.aux_sym_260, ∃ u : Matrix (Fin (aux_sym_3558 L J₀)) (Fin (aux_sym_3558 L J₀)) ℂ, u.det ≠ 0 ∧
        aux_sym_7426 ℂ γ.1 * of (B τ) = of (B (a γ τ)) * u ∧ j γ τ = u.det) ∧
      ∀ γ, aux_sym_8435 (aux_sym_108 c.aux_sym_260) (j γ) ∧ ∀ p q, aux_sym_8435 (aux_sym_108 c.aux_sym_260) fun τ => a γ τ p q := by
    have k : ∀ (γ : Γ) τ x, c.aux_sym_9773 τ x → _ := fun γ τ x o => (aux_sym_6691 _ _ (hφ _ (complex_lem_254 (aux_sym_1524 γ) (aux_sym_6691 τ x o).1).1)).2.2 _
      (complex_lem_254 (aux_sym_1524 γ) (aux_sym_6691 τ x o).1)
    refine ⟨fun γ τ => of (T (aux_sym_7426 ℂ γ.1 * of (B τ) :)), fun γ τ => d (aux_sym_7426 ℂ γ.1 * of (B τ) :), fun γ τ x o => ?_,
      fun γ τ hτ => ?_, fun γ => ?_⟩
    · beta_reduce
      rw [(k γ τ x o).1]
      exact hφ _ (complex_lem_254 (aux_sym_1524 γ) (aux_sym_6691 τ x o).1).1
    · obtain ⟨x, -, o⟩ := pt τ hτ
      obtain ⟨e, u, u1, aux_sym_8753, aux_sym_10939⟩ := k γ τ x o
      exact ⟨u, u1, aux_sym_8753.trans (congrArg (fun s => of (B s) * u) e.symm), aux_sym_10939⟩
    have aux_sym_7635 : DifferentiableOn ℂ (fun (τ : Fin g → Fin g → ℂ) => ((aux_sym_7426 ℂ γ.1 * of (B (of τ)) :) : aux_sym_2504 L J₀))
        {τ | of τ ∈ aux_sym_108 c.aux_sym_260} := differentiableOn_pi.2 fun p => differentiableOn_pi.2 fun q =>
      DifferentiableOn.fun_sum (u := Finset.univ) fun r _ => DifferentiableOn.const_mul (aux_sym_8407 r q) (aux_sym_7426 ℂ γ.1 p r)
    have aux_sym_4725 : Set.MapsTo (fun (τ : Fin g → Fin g → ℂ) => ((aux_sym_7426 ℂ γ.1 * of (B (of τ)) :) : aux_sym_2504 L J₀))
        {τ | of τ ∈ aux_sym_108 c.aux_sym_260} {F | ∃ x, AuxNs564 L J₀ x F} := fun τ hτ =>
      (pt _ hτ).elim fun x o => ⟨_, complex_lem_254 (aux_sym_1524 γ) (aux_sym_6691 _ x o.2).1⟩
    exact ⟨d1.differentiableOn.comp aux_sym_7635 aux_sym_4725, fun p q =>
      differentiableOn_pi.1 (differentiableOn_pi.1 (t1.differentiableOn.comp aux_sym_7635 aux_sym_4725) p) q⟩
  have h_step_21561 : ∀ (γ : Γ), ∀ x ∈ aux_sym_94 L J₀, aux_sym_6671.aux_sym_47 γ.1 x ∈ aux_sym_94 L J₀ ∧ φ (aux_sym_6671.aux_sym_47 γ.1 x) = a γ (φ x) := fun γ x hx =>
    ⟨(aux_sym_1524 γ).2.subset ⟨x, hx, rfl⟩, aux_sym_1952 (hφ _ ((aux_sym_1524 γ).2.subset ⟨x, hx, rfl⟩)) (ha γ _ x (hφ x hx))⟩
  have D : AuxStruct249 c.aux_sym_260 a j fun τ => ‖((of (B τ))ᴴ * aux_sym_9261 L ℂ * of (B τ)).det‖ := by
    refine ⟨h_step_51992.2.1, ⟨_, aux_sym_543.1⟩, fun τ hτ => ?_, aux_sym_5811, fun γ => ?_, fun γ τ hτ => ?_,
      nu g n m L J₀ c h B fun τ x o => ⟨(aux_sym_6691 τ x o).1, (aux_sym_6691 τ x o).2.1⟩, (aux_sym_1125 g n m L J₀ c h Γ a ar.1 ha).2,
      (aux_sym_1125 g n m L J₀ c h Γ a ar.1 ha).1⟩
    · obtain ⟨x, -, o⟩ := pt τ hτ
      refine ⟨aux_sym_1952 (ha 1 τ x o) ((show aux_sym_6671.aux_sym_47 1 x = x from (congrArg (· *ᵥ x) aux_eq_lem_9070).trans (one_mulVec x)).symm ▸ o),
        fun γ => ⟨(ha γ τ x o).1, fun δ => ?_⟩⟩
      have e : a (δ * γ) τ = a δ (a γ τ) := aux_sym_1952 (ha _ τ x o) ((show aux_sym_6671.aux_sym_47 (δ.1 * γ.1) x = aux_sym_6671.aux_sym_47 δ.1 (aux_sym_6671.aux_sym_47 γ.1 x) from
        (congrArg (· *ᵥ x) (aux_eq_lem_4990 δ.1 γ.1)).trans (mulVec_mulVec _ _ _).symm).symm ▸ ha δ _ _ (ha γ τ x o))
      obtain ⟨u, -, aux_sym_8753, aux_sym_10939⟩ := hj γ τ hτ
      obtain ⟨v, -, v2, v3⟩ := hj δ _ (ha γ τ x o).1
      obtain ⟨w, -, aux_sym_2416, aux_sym_9490⟩ := hj (δ * γ) τ hτ
      rw [show aux_sym_7426 ℂ (δ * γ).1 = _ from aux_eq_lem_4990 δ.1 γ.1, Matrix.mul_assoc, aux_sym_8753, ← Matrix.mul_assoc, v2, Matrix.mul_assoc,
        ← e] at aux_sym_2416
      exact ⟨e, by rw [aux_sym_9490, aux_sym_10939, v3, ← aux_lem_114 (aux_sym_6691 _ _ (ha _ τ x o)).1.2.2 aux_sym_2416, det_mul]⟩
    · obtain ⟨f, ψ, u, v⟩ := aux_sym_7098 γ.1 (aux_sym_1524 γ)
      exact ⟨f, ψ, u, fun τ hτ => (pt τ hτ).elim fun x o => by rw [(ha γ τ x o.2).2, v, o.2.2]⟩
    · obtain ⟨u, -, aux_sym_8753, aux_sym_10939⟩ := hj γ τ hτ
      rw [aux_sym_10939, ← aux_decl_156, ← aux_sym_8753, aux_eq_lem_14987 (aux_sym_1524 γ)]
  have aux_sym_3459 : ∀ {k f}, aux_sym_6671.AuxNs2025 L J₀ Γ k f → ∀ x ∈ aux_sym_94 L J₀, f (B (φ x)) = 0 ↔ ∀ F, AuxNs564 L J₀ x F → f F = 0 :=
    fun {k f} hf x hx => ⟨fun e F u => by
      obtain ⟨-, v, v1, v2, -⟩ := (aux_sym_6691 _ x (hφ x hx)).2.2 F u
      have := hf.wt x _ (aux_sym_6691 _ x (hφ x hx)).1 v v1
      rw [← v2, e] at this
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero k v1), fun e => e _ (aux_sym_6691 _ x (hφ x hx)).1⟩
  let 𝓕 : Set ((Fin n → ℝ) → ℂ) := {f' | ∃ f k, aux_sym_6671.AuxNs2025 L J₀ Γ k f ∧ f' = fun x => f (B (φ x))}
  have ce : aux_sym_6671.aux_sym_223 L J₀ Γ = aux_sym_223 (aux_sym_94 L J₀) 𝓕 := funext fun W => propext
    ⟨fun ⟨S, u, e⟩ => ⟨(fun f x => f (B (φ x))) '' S, fun _ ⟨f, v, w⟩ => (u f v).elim fun k y => ⟨f, k, y, w.symm⟩,
      e.trans (Set.ext fun x => and_congr_right fun hx => (forall₂_congr fun f v => (u f v).elim fun k y =>
        (aux_sym_3459 y x hx).symm).trans (Set.forall_mem_image (f := fun (f : aux_sym_2504 L J₀ → ℂ) x => f (B (φ x)))
          (p := fun f' => f' x = 0)).symm)⟩,
    fun ⟨S, u, e⟩ => ⟨{f | (∃ k, aux_sym_6671.AuxNs2025 L J₀ Γ k f) ∧ (fun x => f (B (φ x))) ∈ S}, fun _ v => v.1,
      e.trans (Set.ext fun x => and_congr_right fun hx => ⟨fun v f w => w.1.elim fun k y => (aux_sym_3459 y x hx).1 (v _ w.2),
        fun v f' w => by
          obtain ⟨f, k, y, rfl⟩ := u w
          exact (aux_sym_3459 y x hx).2 (v f ⟨⟨k, y⟩, w⟩)⟩)⟩⟩
  have sp : ∀ (𝔨 : Lie g) U, 𝔨 ≤ c.aux_sym_260 → (∀ τ x, c.aux_sym_9773 τ x → (τ ∈ aux_sym_108 𝔨 ↔ x ∈ aux_sym_6671.aux_sym_108 L J₀ U)) →
      ((aux_sym_108 𝔨).Nonempty ↔ (aux_sym_6671.aux_sym_108 L J₀ U).Nonempty) ∧ {x | ∃ γ ∈ Γ, ∃ y ∈ aux_sym_6671.aux_sym_108 L J₀ U, x = aux_sym_6671.aux_sym_47 γ y} =
        aux_sym_94 L J₀ ∩ φ ⁻¹' aux_decl_279 a ⊤ (aux_sym_108 𝔨) := fun 𝔨 U le e => by
    have up : ∀ τ ∈ aux_sym_108 𝔨, ∃ y ∈ aux_sym_6671.aux_sym_108 L J₀ U, c.aux_sym_9773 τ y := fun τ ⟨u, Y, v, w⟩ =>
      (pt τ ⟨u, Y, Submodule.span_mono (Set.image_mono le) v, w⟩).imp fun y o => ⟨(e τ y o.2).1 ⟨u, Y, v, w⟩, o.2⟩
    refine ⟨⟨fun ⟨τ, u⟩ => (up τ u).imp fun _ o => o.1, fun ⟨x, u⟩ => ⟨_, (e _ x (hφ x u.1)).2 u⟩⟩, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨γ, u, y, v, rfl⟩
      exact ⟨(h_step_21561 ⟨γ, u⟩ y v.1).1, ⟨γ, u⟩, trivial, _, (e _ y (hφ y v.1)).2 v, (h_step_21561 ⟨γ, u⟩ y v.1).2⟩
    · rintro ⟨hx, γ, -, τ, u, v⟩
      obtain ⟨y, aux_sym_2778, y2⟩ := up τ u
      exact ⟨γ.1, γ.2, y, aux_sym_2778, h_step_20730 (hφ x hx) (v.symm ▸ ha γ τ y y2)⟩
  have z := AuxNs383.aux_sym_3673.aux_sym_3069 _ _ (aux_sym_94 L J₀) (aux_sym_108 c.aux_sym_260) φ 𝓕
    (subgroupComplexNormDef c.aux_sym_260 a j (fun τ => ‖((of (B τ))ᴴ * aux_sym_9261 L ℂ * of (B τ)).det‖) ⊤) (aux_sym_6671.AuxNs5216 L J₀ Γ) (AuxNs5216 c.aux_sym_260 a ⊤)
    (fun p q => ∃ γ ∈ Γ, q = aux_sym_6671.aux_sym_47 γ p) (fun p q => ∃ γ, q = a γ p) _
    (Set.Subset.antisymm (fun _ ⟨x, u, e⟩ => e ▸ (hφ x u).1) fun τ u => (pt τ u).imp fun x o => ⟨o.1, aux_sym_1952 (hφ x o.1) o.2⟩)
    (by
      rintro _ ⟨f, k, hf, rfl⟩
      obtain ⟨C, hC⟩ := hf.bdd
      refine ⟨fun τ => f (B τ), ⟨k, hf.holo.differentiableOn.comp (differentiableOn_pi.2 fun p => differentiableOn_pi.2
        fun q => aux_sym_8407 p q) fun τ u => (pt _ u).imp fun x o => (aux_sym_6691 _ x o.2).1, fun γ _ τ u => ?_, C, fun τ u =>
          (pt τ u).elim fun x o => hC x _ (aux_sym_6691 τ x o.2).1⟩, fun _ _ => Iff.rfl⟩
      obtain ⟨x, -, o⟩ := pt τ u
      obtain ⟨v, v1, v2, v3⟩ := hj γ τ u
      have := hf.wt _ _ (aux_sym_6691 _ _ (ha γ τ x o)).1 v v1
      rw [← v2, hf.inv γ.1 γ.2 x _ (aux_sym_6691 τ x o).1, ← v3, mul_comm] at this
      exact this.symm)
    (by
      rintro f ⟨k, f1, f2, C, aux_sym_2616⟩
      have fr : ∀ x F, AuxNs564 L J₀ x F → _ := fun x F u => (aux_sym_6691 _ x (hφ x u.1)).2.2 F u
      refine ⟨_, ⟨fun F => f (of (T F)) * (d F ^ k)⁻¹, k, ⟨(((aux_sym_1335 g _ _ h_step_51992).1 f f1).comp t1 fun F ⟨x, u⟩ =>
        show of (T F) ∈ aux_sym_108 c.aux_sym_260 from (fr x F u).1.symm ▸ (hφ x u.1).1).mul ((d1.pow k).inv fun F ⟨x, u⟩ =>
          pow_ne_zero k ((fr x F u).2.elim fun v w => w.2.2.symm ▸ w.1)), fun x F u v v1 => ?_, fun γ hγ x F u => ?_,
        C, fun x F u => ?_⟩, rfl⟩, fun x hx => ?_⟩
      · obtain ⟨e, w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := fr x F u
        obtain ⟨aux_sym_2778, y2⟩ := aux_sym_4684 (hφ x u.1) (of F * v :) ((det_mul w v).symm ▸ mul_ne_zero aux_sym_3055 v1)
          ((congrArg (· * v) aux_sym_2416).trans (Matrix.mul_assoc _ _ _))
        rw [aux_sym_2778, y2, e, aux_sym_9490, det_mul, mul_pow]
        field_simp
      · obtain ⟨e, w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := fr x F u
        obtain ⟨v, v1, v2, v3⟩ := hj ⟨γ, hγ⟩ _ (hφ x u.1).1
        obtain ⟨aux_sym_2778, y2⟩ := aux_sym_4684 (ha ⟨γ, hγ⟩ _ x (hφ x u.1)) (aux_sym_7426 ℂ γ * of F :) ((det_mul v w).symm ▸ mul_ne_zero v1 aux_sym_3055)
          ((congrArg (aux_sym_7426 ℂ γ * ·) aux_sym_2416).trans (((Matrix.mul_assoc _ _ _).symm.trans (congrArg (· * w) v2)).trans
            (Matrix.mul_assoc _ _ _)))
        rw [aux_sym_2778, y2, e, aux_sym_9490, det_mul, mul_pow, f2 _ trivial _ (hφ x u.1).1, v3]
        field_simp
      · obtain ⟨e, w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := fr x F u
        refine le_trans (le_of_eq ?_) (aux_sym_2616 _ (hφ x u.1).1)
        have := norm_ne_zero_iff.2 aux_sym_3055
        rw [e, aux_sym_9490, aux_sym_2416, aux_decl_156, norm_mul, norm_inv, norm_pow, mul_pow (‖w.det‖ ^ 2), ← pow_mul, mul_comm 2 k, pow_mul]
        field_simp
      · obtain ⟨aux_sym_2778, y2⟩ := aux_sym_4684 (hφ x hx) (B (φ x)) (det_one.trans_ne one_ne_zero) (Matrix.mul_one _).symm
        beta_reduce
        rw [aux_sym_2778, y2, det_one, one_pow, inv_one, mul_one])
    (fun W => ⟨fun ⟨U, u, v, e⟩ => (s1 U u).elim fun 𝔨 k => ⟨_, ⟨𝔨, k.1, (sp 𝔨 U k.1 k.2).1.2 v, rfl⟩,
      e.trans (sp 𝔨 U k.1 k.2).2⟩, fun ⟨_, ⟨𝔨, aux_sym_5336, aux_sym_5555, e⟩, e'⟩ => (s2 𝔨 aux_sym_5336 aux_sym_5555).elim fun U u =>
        ⟨U, u.1, (sp 𝔨 U aux_sym_5336 u.2).1.1 aux_sym_5555, (e'.trans (by rw [e])).trans (sp 𝔨 U aux_sym_5336 u.2).2.symm⟩⟩)
    (fun p hp q => ⟨fun ⟨γ, u, e⟩ => e ▸ ⟨(h_step_21561 ⟨γ, u⟩ p hp).1, ⟨γ, u⟩, (h_step_21561 ⟨γ, u⟩ p hp).2⟩, fun ⟨u, γ, e⟩ =>
      ⟨γ.1, γ.2, h_step_20730 (hφ q u) (e.symm ▸ ha γ _ p (hφ p hp))⟩⟩)
    (main g _ _ a j _ D (aux_sym_8860 g n m L J₀ c h Γ a ar ha) _ aux_sym_543.1)
  rw [← hd] at z
  unfold aux_sym_6671.auxDef_3 aux_sym_6671.auxDef_13087 aux_sym_6671.auxDef_552 aux_sym_6671.auxDef_1201 aux_sym_6671.aux_sym_3781 aux_sym_6671.dim aux_sym_6671.aux_decl_20 aux_sym_6671.auxDef_14139
  rw [ce]
  refine ⟨⟨fun x hx => ?_, z.1.2.2⟩, z.2⟩
  have := z.1.1 x hx
  rwa [show aux_decl_443 (fun p q => ∃ γ ∈ Γ, q = aux_sym_6671.aux_sym_47 γ p) {x} = {q | ∃ γ ∈ Γ, q = aux_sym_6671.aux_sym_47 γ x} from
    Set.ext fun _ => exists_eq_left] at this

end aux_sym_2281.AuxNs2912
