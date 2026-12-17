import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule15
import Proofs.Valuation.ValuationDerivationMatrixEq10
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule5
import Proofs.Submodule.SubmoduleAlgHomFinsetEq2

set_option autoImplicit false
noncomputable section
namespace AuxNs2028.AuxNs2720
open aux_sym_10583 Submodule Set Filter aux_sym_9017 aux_sym_9017.AuxNs5053 Pointwise
open AuxNs5267.aux_sym_2504 (AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773 aux_sym_2528 aux_sym_646)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22 aux_sym_6199 aux_sym_6815)
open AuxNs5267.aux_sym_9203.aux_sym_10644 (aux_iff_lem_1205 aux_eq_lem_8291)
open AuxNs5267.aux_sym_9203.aux_sym_3759 (alg_hom_eq_lem_127 aux_lem_27184 eventually_prod_eq_of_submodule_lem eventually_eq_lem_48 prime_eventually_lem prod_mem_of_submodule_finset_lem_2 aux_eq_lem_8509)
open AuxNs5946 (aux_sym_7787)
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra aux_sym_7787 Ω] [Algebra Ω R] [Algebra aux_sym_7787 R] [Algebra Ω L] [Algebra aux_sym_7787 L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I]
def aux_sym_7342 (W : aux_sym_7879 aux_sym_7787) (t : τ → Ω) (y : κ → R) (m : ℕ) (P : ∀ p [aux_sym_9773 (W Ω p) (W R p)], (aux_sym_5292 (W R p) →+ aux_sym_5292 (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W Ω p) (W R p)] C j, AuxNs720 p (aux_sym_4713 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = m * j + 1 → P p C j
def aux_sym_995 (W : aux_sym_7879 aux_sym_7787) (t : τ → Ω) (y : κ → R) (m : ℕ) (U H V : Submodule Ω R) : Prop :=
  aux_sym_7342 W t y m fun p _ C j => ∀ g ∈ aux_sym_2528 (W Ω p) (W R p) U ^ j * aux_sym_2528 _ _ H, C g ∈ aux_sym_2528 (W Ω p) (W R p) V
variable {W : aux_sym_7879 aux_sym_7787} {ι : I → R →ₐ[Ω] L} [IsScalarTower aux_sym_7787 Ω R] [IsScalarTower aux_sym_7787 Ω L] [aux_sym_7723 aux_sym_7787 Ω] [aux_sym_7723 aux_sym_7787 R] [aux_sym_7723 aux_sym_7787 L] {t : τ → Ω} {y : κ → R}
theorem aux_sym_9845 (lim : AuxNs5132) (hW : aux_sym_22 W) {D₀ D₁} (f₀ : AuxStruct153 (k := aux_sym_7787) t D₀) (f₁ : AuxStruct153 (k := aux_sym_7787) (Sum.elim (algebraMap Ω R ∘ t) y) D₁) {m : ℕ} (m0 : 0 < m) {v h : Set R} (aux_sym_6865 : v.Finite)
    (aux_sym_10434 : h.Finite) {V : Submodule Ω R} (mem : ∀ g, (∀ O, aux_sym_10287 aux_sym_7787 O → aux_sym_8736 D₁ O m (span aux_sym_7787 (insert 1 (range (algebraMap Ω R ∘ t))) ^ (Fintype.card τ * m) * span aux_sym_7787 v)
      (span aux_sym_7787 (insert 1 (range (algebraMap Ω R ∘ t))) ^ Fintype.card τ * span aux_sym_7787 h) g) → g ∈ V) : aux_sym_995 W t y m (span Ω v) (span Ω h) V := by
  have aux_sym_3610 := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have f1 := fun n => (fg_span (R := aux_sym_7787) aux_sym_3610).pow n
  obtain ⟨M, -, aux_sym_1573, -, hM⟩ := lim W hW R (τ ⊕ κ) _ m 1 _ _ m0 ((f1 (Fintype.card τ * m)).mul (fg_span aux_sym_6865)) ((f1 (Fintype.card τ)).mul (fg_span aux_sym_10434)) D₁ f₁
  have aux_sym_7961 : ∀ g ∈ M, g ∈ V := fun g hg => mem g fun O o β b c => hM O o 0 β b c g hg
  unfold aux_sym_995 aux_sym_7342
  unfold AuxNs5267.aux_sym_9203.aux_sym_8606 at aux_sym_1573
  filter_upwards [aux_sym_1573, (aux_sym_6199 W hW aux_sym_7787 R).1, (aux_sym_6199 W hW aux_sym_7787 Ω).1, (aux_sym_6815 W hW Ω R).2 τ t D₀ (aux_sym_53 f₀), prime_eventually_lem, ((aux_sym_6199 W hW aux_sym_7787 R).2.2.2 _ _ (f1 (Fintype.card τ * m)) (fg_span aux_sym_6865)).1,
    ((aux_sym_6199 W hW aux_sym_7787 R).2.2.2 _ _ (f1 (Fintype.card τ)) (fg_span aux_sym_10434)).1, eventually_eq_lem_48 aux_sym_6199 hW aux_sym_7787 aux_sym_3610 (Fintype.card τ * m), eventually_eq_lem_48 aux_sym_6199 hW aux_sym_7787 aux_sym_3610 (Fintype.card τ),
    (aux_sym_6199 W hW aux_sym_7787 R).2.2.1 _ aux_sym_6865, (aux_sym_6199 W hW aux_sym_7787 R).2.2.1 _ aux_sym_10434, (aux_sym_6199 W hW Ω R).2.2.1 _ aux_sym_6865, (aux_sym_6199 W hW Ω R).2.2.1 _ aux_sym_10434] with p aux_sym_1573 aux_sym_9003 aux_sym_6212 f2 hp aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089 aux_sym_4226 c1 c2 _ C j hC hj g hg
  obtain ⟨⟨_⟩, _, _⟩ := aux_sym_9003
  obtain ⟨⟨_⟩, -⟩ := aux_sym_6212
  obtain ⟨E, f2, -⟩ := f2
  obtain ⟨C₀, hC₀⟩ := aux_sym_646 p _ _ τ _ E hp f2
  have e1 : aux_sym_4713 (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) ∘ aux_sym_4713 _ ∘ t)) := by
    rw [image_insert_eq, aux_eq_lem_8509, ← range_comp]
    exact congrArg (fun f => insert 1 (range f)) (funext fun l => (alg_hom_eq_lem_127 _ _).symm)
  rw [c1.1, c2.1] at hg
  refine aux_sym_9017.AuxNs6253.mem_of_submodule_alg_hom_lem (k := aux_sym_5292 (W aux_sym_7787 p)) p C hC.lin (aux_sym_4713 _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
  obtain ⟨x', hx', e⟩ := aux_sym_1573 C hC j 1 (Finset.mem_singleton_self _) hj x (by
    rw [aux_sym_8407.1, aux_sym_6691.1, aux_sym_5404, aux_sym_9087, aux_sym_7089.1, aux_sym_4226.1, aux_decl_124, e1, ← hj]
    exact hx)
  exact subset_span ⟨x', aux_sym_7961 x' hx', e⟩
theorem aux_sym_10871 (hW : aux_sym_22 W) (t : τ → Ω) {M B : Submodule aux_sym_7787 L} (𝒦 : Submodule aux_sym_7787 L) (aux_sym_6060 : M.FG) (hB : B = span aux_sym_7787 (insert 1 (range (algebraMap Ω L ∘ t)))) (m q : ℕ) :
    ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W aux_sym_7787 p) (W L p)] [aux_sym_9773 (W Ω p) (W L p)] j, p = m * j + 1 → aux_sym_2528 (W aux_sym_7787 p) (W L p) (M * B ^ (q * m)) ^ j * aux_sym_2528 _ _ 𝒦 =
      span (aux_sym_5292 (W aux_sym_7787 p)) (insert 1 (range (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W L p)) ∘ aux_sym_4713 _ ∘ t))) ^ (q * (p - 1)) * (aux_sym_2528 _ _ M ^ j * aux_sym_2528 _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have aux_sym_10569 : B.FG := hB ▸ fg_span f
  filter_upwards [((aux_sym_6199 W hW aux_sym_7787 L).2.2.2 _ _ aux_sym_6060 (aux_sym_10569.pow (q * m))).1, eventually_eq_of_submodule_lem hW aux_sym_10569 (q * m), (aux_sym_6199 W hW aux_sym_7787 L).2.2.1 _ f] with p a b c _ _ j hp
  have e1 : p - 1 = m * j := Nat.sub_eq_of_eq_add hp
  have aux_sym_7858 : aux_sym_2528 (W aux_sym_7787 p) (W L p) B = span (aux_sym_5292 (W aux_sym_7787 p)) (insert 1 (range (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W L p)) ∘ aux_sym_4713 _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, aux_eq_lem_8509, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (alg_hom_eq_lem_127 _ _).symm)
  rw [e1, a.1, b, aux_sym_7858]
  exact aux_sym_7377 _ _ _ _ _ _
theorem aux_sym_62 (aux_sym_8058 : submoduleAlgHomCardDef) (lim : AuxNs5132) (hW : aux_sym_22 W) {D₀ D₁ D₂} (f₀ : AuxStruct153 (k := aux_sym_7787) t D₀) (f₁ : AuxStruct153 (k := aux_sym_7787) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : AuxStruct153 (k := aux_sym_7787) (Z t y ι) D₂) {U H V : Submodule Ω R} {𝒰 𝒦 : Submodule aux_sym_7787 L} (fU : U.FG) (aux_sym_3413 : H.FG) (aux_sym_3082 : V.FG) (h_step_11249 : 𝒰.FG) (h_step_7539 : 𝒦.FG) {m : ℕ} (m0 : 0 < m)
    (h_step_37710 : span Ω (𝒰 : Set L) = pm ι U) (h_step_45517 : span Ω (𝒦 : Set L) = pm ι H) (cl : aux_sym_995 W t y m U H V) : ∃ M : Submodule aux_sym_7787 L, M.FG ∧
      (∀ g ∈ M, g ∈ pm ι V ∧ ∀ O, aux_sym_10287 aux_sym_7787 O → aux_sym_8736 D₂ O m (𝒰 * span aux_sym_7787 (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * m)) 𝒦 g) ∧
      aux_sym_7342 W t y m fun p _ C j => ∀ F ≤ aux_sym_2528 (W Ω p) (W R p) V, AuxNs3403 p (aux_sym_4713 _ ∘ y) C (aux_sym_2528 _ _ U ^ j * aux_sym_2528 _ _ H) F → AuxNs4273 W ι p (aux_decl_159 W V p F) M := by
  obtain ⟨B, hB⟩ : ∃ B, B = span aux_sym_7787 (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  rw [← hB]
  have aux_sym_10569 : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have ke := aux_sym_10871 hW t 𝒦 h_step_11249 hB m (Fintype.card τ)
  have cr := aux_sym_1814 aux_sym_8058 hW f₀ f₁ f₂
  obtain ⟨M, aux_sym_6060, aux_sym_3479, aux_sym_6281, val⟩ := lim W hW L _ (Z t y ι) m 1 _ _ m0 (h_step_11249.mul (aux_sym_10569.pow (Fintype.card τ * m))) h_step_7539 D₂ f₂
  unfold aux_sym_995 aux_sym_7342 at cl
  unfold aux_sym_7342
  have h_step_731 := aux_sym_6281 Ω (pm ι V) (prod_mem_of_submodule_finset_lem_2 Finset.univ fun i => aux_sym_3082.map (ι i).toLinearMap) (by
    unfold AuxNs5267.aux_sym_9203.aux_sym_8606
    filter_upwards [eventually_nonempty_lem Ω R L hW, hom ι hW, cr, ke, cl, alg_hom_eventually_eq_of_submodule_lem ι hW aux_sym_3082, alg_hom_eventually_eq_of_submodule_lem ι hW fU, alg_hom_eventually_eq_of_submodule_lem ι hW aux_sym_3413, eventually_eq_of_submodule_lem_2 Ω hW h_step_11249, eventually_eq_of_submodule_lem_2 Ω hW h_step_7539] with p o hm cr ke cl bV h_step_5063 aux_sym_3176 bu aux_sym_3409 _ C' hC' j r hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    obtain rfl := Finset.mem_singleton.1 hr
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := aux_sym_8248 (W aux_sym_7787 p) (W Ω p) (W L p)
    have a := (sec ι' h C C' hC hC' _ _ (cl C j hC hp)).1 g (aux_sym_216 ι' (aux_sym_4713 _ ∘ t) (M := aux_sym_2528 (W aux_sym_7787 p) (W L p) 𝒰)
      (Eq.trans bu (by rw [h_step_37710]; exact h_step_5063 ι' h)).le (Eq.trans aux_sym_3409 (by rw [h_step_45517]; exact aux_sym_3176 ι' h)) ((ke j hp).le hg))
    obtain ⟨g', a1, -, a2⟩ := aux_iff_lem_1205.1 ((bV ι' h).ge a)
    exact ⟨g', a1, a2⟩)
  refine ⟨M, aux_sym_6060, fun g hg => ⟨h_step_731 hg, fun O o β b c => val O o 0 β b c g hg⟩, ?_⟩
  unfold AuxNs5267.aux_sym_9203.aux_sym_8606 at aux_sym_3479
  filter_upwards [eventually_nonempty_lem Ω R L hW, hom ι hW, cr, ke, alg_hom_eventually_eq_of_submodule_lem ι hW fU, alg_hom_eventually_eq_of_submodule_lem ι hW aux_sym_3413, eventually_eq_of_submodule_lem_2 Ω hW h_step_11249, eventually_eq_of_submodule_lem_2 Ω hW h_step_7539, aux_sym_3479] with p o hm cr ke h_step_5063 aux_sym_3176 bu aux_sym_3409 aux_sym_7426 _ C j hC hp F lF on _ T hT
  obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
  obtain ⟨ι', h, h'⟩ := hm
  obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
  have := aux_sym_8248 (W aux_sym_7787 p) (W Ω p) (W L p)
  obtain rfl : T = pm ι' F := hT.trans (prod_eq_of_submodule_alg_hom_lem h h' lF)
  have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (aux_sym_2528 _ _ 𝒰 ^ j * aux_sym_2528 _ _ 𝒦) on.2 (by rw [submodule_eq_lem_33, bu, aux_sym_3409, h_step_37710, h_step_45517, h_step_5063 ι' h, aux_sym_3176 ι' h, eq_of_submodule_lem_52])
  refine e1.ge.trans (span_mono ?_)
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), aux_sym_7426 C' hC' j _ (Finset.mem_singleton_self _) hp g ((ke j hp).ge hg)⟩
theorem nz (hW : aux_sym_22 W) {a : R} (h : a ≠ 0) : ∀ᶠ p in aux_sym_8188, aux_sym_4713 (W R p) a ≠ 0 := by
  filter_upwards [hW.mem R a, hW.mem R a⁻¹] with p m m'
  have := aux_eq_lem_8291 m m'
  rw [mul_inv_cancel₀ h, aux_eq_lem_8509] at this
  exact left_ne_zero_of_mul_eq_one this.symm
theorem of_submodule_lem_8 (hW : aux_sym_22 W) {U K : Submodule Ω R} (f : U.FG) (f' : K.FG) (j : ℕ) : ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W Ω p) (W R p)], aux_sym_2528 (W Ω p) (W R p) (U ^ j * K) = aux_sym_2528 _ _ U ^ j * aux_sym_2528 _ _ K := by
  filter_upwards [eventually_prod_eq_of_submodule_lem aux_sym_6199 hW (Finset.range j) fun _ => f, ((aux_sym_6199 W hW Ω R).2.2.2 _ _ (f.pow j) f').1] with p a b _
  have := a
  rw [Finset.prod_const, Finset.prod_const, Finset.card_range] at this
  rw [b.1, this]
theorem aux_decl_371 (aux_sym_3421 : auxDef_2040) (hW : aux_sym_22 W) {D₀ D₁} (f₀ : AuxStruct153 (k := aux_sym_7787) t D₀) (f₁ : AuxStruct153 (k := aux_sym_7787) (Sum.elim (algebraMap Ω R ∘ t) y) D₁) {U V : Submodule Ω R} {K : ℕ → Submodule Ω R} (fU : U.FG)
    (aux_sym_3082 : V.FG) {n m : ℕ} (lt : Module.finrank Ω V < n) (aux_sym_4889 : ∀ i ≤ n, (K i).FG ∧ K i ≠ ⊥) (ch : AuxNs423 (D₁ <| .inl ·) U K n) {ρ : R} (r : ρ ≠ 0)
    (hρ : span Ω {ρ} * span Ω (insert 1 (range y)) ^ ((Fintype.card κ + 2) * m) ≤ U) (cl : ∀ i : Fin (n + 1), aux_sym_995 W t y m U (U ^ (n - i) * K i) V) :
    aux_sym_7342 W t y m fun p _ C j => ∃ i : Fin (n + 1), ∃ F ≤ aux_sym_2528 (W Ω p) (W R p) V, AuxNs3403 p (aux_sym_4713 _ ∘ y) C (aux_sym_2528 _ _ U ^ j * aux_sym_2528 _ _ (U ^ (n - i) * K i)) F ∧
      ∃ h ≠ 0, ∀ x ∈ insert 1 (range (aux_sym_4713 (W R p) ∘ y)), h * x ∈ F := by
  have := Module.Finite.iff_fg.2 aux_sym_3082
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  choose η h_step_17050 h_step_25330 using fun i : Fin (n + 1) => aux_sym_5 y r hρ (aux_sym_4889 i i.is_le).2 (n - i)
  have aux_sym_4598 := (finite_range y).insert 1
  unfold aux_sym_995 aux_sym_7342 at cl
  unfold aux_sym_7342
  filter_upwards [eventually_all.2 cl, (aux_sym_6199 W hW aux_sym_7787 Ω).1, (aux_sym_6199 W hW aux_sym_7787 R).1, prime_eventually_lem, (aux_sym_6815 W hW Ω R).2 τ t D₀ (aux_sym_53 f₀), (aux_sym_6815 W hW R R).2 _ _ D₁ (aux_sym_53 f₁),
    (aux_sym_6199 W hW Ω R).2.2.1 _ (finite_range g), eventually_all.2 fun i : Fin (n + 1) => of_submodule_lem_8 hW fU (aux_sym_4889 i i.is_le).1 (n - i), eventually_all.2 fun i => nz hW (h_step_25330 i), nz hW r,
    of_submodule_lem_8 hW (fg_span (R := Ω) aux_sym_4598) (fg_span_singleton ρ) ((Fintype.card κ + 2) * m), (aux_sym_6199 W hW Ω R).2.2.1 _ aux_sym_4598, (aux_sym_6199 W hW Ω R).2.2.1 _ (finite_singleton ρ)]
    with p c1 aux_sym_9003 aux_sym_6212 pp aux_sym_5336 aux_sym_5555 aux_sym_5862 aux_sym_9925 h_step_55537 h_step_19978 aux_sym_8407 aux_sym_6691 aux_sym_5404 _ C j hC hp
  replace c1 := fun i => c1 i C j hC hp
  have lin := hC.lin
  obtain ⟨⟨_⟩, _, _⟩ := aux_sym_9003
  obtain ⟨⟨_⟩, -⟩ := aux_sym_6212
  obtain ⟨E₀, g₀, -⟩ := aux_sym_5336
  obtain ⟨Δ, f, hΔ⟩ := aux_sym_5555
  have := aux_sym_8248 (W aux_sym_7787 p) (W Ω p) (W R p)
  have aux_sym_3994 : aux_sym_4713 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) ∘ aux_sym_4713 (W Ω p) ∘ t) (aux_sym_4713 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    exacts [(alg_hom_eq_lem_127 _ _).symm, rfl]
  rw [aux_sym_3994] at f hC
  have aux_sym_10544 : aux_sym_2528 (W Ω p) (W R p) V = span _ (range (aux_sym_4713 (W R p) ∘ g)) :=
    (congrArg (aux_sym_2528 (W Ω p) (W R p)) hg.symm).trans (aux_sym_5862.1.trans (congrArg (span _) (range_comp _ _).symm))
  have aux_sym_9404 : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → aux_sym_4713 _ a * aux_sym_4713 _ b ∈ aux_sym_2528 (W Ω p) (W R p) U := fun p q h => subset_span ⟨_, h, aux_eq_lem_8291 p q⟩
  have e : ∀ i : Fin (n + 1), aux_sym_2528 (W Ω p) (W R p) U ^ (j + n - i) * aux_sym_2528 _ _ (K i) = aux_sym_2528 _ _ U ^ j * aux_sym_2528 _ _ (U ^ (n - i) * K i) := fun i => by
    rw [aux_sym_9925 i, Nat.add_sub_assoc i.is_le, pow_add, mul_assoc]
  have h_step_45353 : span (aux_sym_5292 (W Ω p)) {aux_sym_4713 (W R p) ρ} * span _ (insert 1 (range (aux_sym_4713 (W R p) ∘ y))) ^ ((Fintype.card κ + 2) * m) ≤ aux_sym_2528 (W Ω p) (W R p) U := by
    have : aux_sym_2528 (W Ω p) (W R p) _ ≤ aux_sym_2528 (W Ω p) (W R p) U := span_mono (image_mono ((mul_comm _ _).trans_le hρ))
    rwa [aux_sym_8407, aux_sym_6691.1, aux_sym_5404.1, image_singleton, image_insert_eq, aux_eq_lem_8509, ← range_comp, mul_comm] at this
  obtain ⟨x1, aux_sym_9368⟩ := aux_sym_3421 p (aux_sym_5292 (W aux_sym_7787 p)) (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) τ κ _ _ E₀ Δ C pp g₀ f hC
  obtain ⟨i, hi, F, lF, on⟩ := aux_sym_9368 (aux_sym_2528 _ _ U) (aux_sym_2528 _ _ V) (fun i => aux_sym_2528 _ _ (K i)) n (j + n) (by rw [aux_sym_10544]; exact fg_span (finite_range _))
    (by rw [aux_sym_10544]; exact ((finrank_range_le_card (aux_sym_4713 (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt) le_add_self (fun i hi v aux_sym_6589 η hη => by
      obtain ⟨v, v1, v2, rfl⟩ := aux_iff_lem_1205.1 aux_sym_6589
      obtain ⟨η, e1, e2, rfl⟩ := aux_iff_lem_1205.1 hη
      obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
      refine ⟨aux_sym_9404 v2 e2 a1, fun a => ?_⟩
      beta_reduce
      rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
      exact ⟨aux_sym_9404 (hΔ _ v v2).1 e2 (a2 a).1, aux_sym_9404 v2 (hΔ _ η e2).1 (a2 a).2⟩) fun i hi g hg => c1 ⟨i, Nat.lt_succ_of_le hi⟩ g ((e ⟨i, Nat.lt_succ_of_le hi⟩).le hg)
  lift i to Fin (n + 1) using Nat.lt_succ_of_le hi
  beta_reduce at on
  rw [e i] at on
  obtain ⟨c, α, h0⟩ := x1 _ (mul_ne_zero (pow_ne_zero j h_step_19978) (h_step_55537 i))
  exact ⟨i, F, lF, on, _, h0, aux_sym_260 C lin _ h_step_45353 hp pp.two_le (show _ ∈ aux_sym_2528 (W Ω p) (W R p) (U ^ (n - i) * K i) from subset_span ⟨_, h_step_17050 i, rfl⟩) on.1 c α⟩
end AuxNs2028.AuxNs2720
