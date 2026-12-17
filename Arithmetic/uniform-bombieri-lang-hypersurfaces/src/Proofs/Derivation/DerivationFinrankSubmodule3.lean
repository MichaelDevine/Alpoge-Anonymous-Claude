import Proofs.Derivation.DerivationSubmoduleLinearMapEq5
import Proofs.Submodule.FinrankSubmoduleAlgHom2
import Proofs.Finset.AlgHomFinsetProd

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs3711.V
open aux_sym_10583 Submodule Set Filter aux_sym_9017 aux_sym_9017.AuxNs5053
open Fintype (card)
open AuxNs5267.aux_sym_2504 (AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773 aux_sym_2528 aux_sym_646)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22 aux_sym_6199 aux_sym_6815)
open AuxNs5267.aux_sym_9203.aux_sym_10644 (aux_iff_lem_1205 aux_eq_lem_8291 prod_eq_lem_56)
open AuxNs5267.aux_sym_9203.aux_sym_3759 (alg_hom_eq_lem_127 eventually_prod_eq_of_submodule_lem eventually_eq_lem_48 prime_eventually_lem prod_mem_of_submodule_finset_lem_2 aux_eq_lem_8509)
open AuxNs5946 (aux_sym_7787)
open AuxNs2028.AuxNs2720 (nz of_submodule_lem_8 aux_sym_7674)
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra aux_sym_7787 Ω] [Algebra Ω R] [Algebra aux_sym_7787 R] [Algebra Ω L] [Algebra aux_sym_7787 L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I]
def aux_sym_2678 (W : aux_sym_7879 aux_sym_7787) (t : τ → Ω) (y : κ → R) (s r : ℕ) (P : ∀ p [aux_sym_9773 (W Ω p) (W R p)], (aux_sym_5292 (W R p) →+ aux_sym_5292 (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W Ω p) (W R p)] C j, AuxNs720 p (aux_sym_4713 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = s * j + (r + 1) → P p C j
def aux_sym_995 (W : aux_sym_7879 aux_sym_7787) (t : τ → Ω) (y : κ → R) (s r a : ℕ) (U H V : Submodule Ω R) : Prop :=
  aux_sym_2678 W t y s r fun p _ C j => ∀ g ∈ aux_sym_2528 (W Ω p) (W R p) U ^ (a * j) * aux_sym_2528 _ _ H, C g ∈ aux_sym_2528 (W Ω p) (W R p) V
variable {W : aux_sym_7879 aux_sym_7787} {ι : I → R →ₐ[Ω] L} [IsScalarTower aux_sym_7787 Ω R] [IsScalarTower aux_sym_7787 Ω L] [aux_sym_7723 aux_sym_7787 Ω] [aux_sym_7723 aux_sym_7787 R] [aux_sym_7723 aux_sym_7787 L] {t : τ → Ω} {y : κ → R}
theorem aux_sym_9845 (lim : AuxNs5132) (hW : aux_sym_22 W) {D₀ D₁} {D : κ → Derivation Ω R R} (f₀ : AuxStruct153 (k := aux_sym_7787) t D₀) (f₁ : AuxStruct153 (k := aux_sym_7787) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (rel : ∀ O, aux_sym_10287 Ω O → ∀ m g γ, aux_sym_6738 D₁ O m g γ ↔ aux_sym_6738 D O m g γ) {s r a : ℕ} (s0 : 0 < s) {U H : Submodule Ω R} (fU : U.FG) (aux_sym_3413 : H.FG) (h_step_731 : U ≤ aux_sym_4644 D s)
    (aux_sym_9436 : H ≤ aux_sym_4644 D ((r + 1) * a + 1)) : aux_sym_995 W t y s r a U H (aux_sym_4644 D (a + 1)) := by
  obtain ⟨v, aux_sym_6865, rfl⟩ := fg_def.1 fU
  obtain ⟨h, aux_sym_10434, rfl⟩ := fg_def.1 aux_sym_3413
  have aux_sym_3610 := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have f1 := fun n => (fg_span (R := aux_sym_7787) aux_sym_3610).pow n
  have f2 := (fg_span (R := aux_sym_7787) aux_sym_6865).pow a
  obtain ⟨M, -, aux_sym_1573, -, hM⟩ := lim W hW R (τ ⊕ κ) _ s (r + 1) _ _ s0 ((f1 (card τ * s)).mul f2) ((f1 (card τ * (r + 1))).mul (fg_span aux_sym_10434)) D₁ f₁
  have aux_sym_7961 : ∀ g ∈ M, g ∈ aux_sym_4644 D (a + 1) := fun g hg => aux_sym_6506.2 fun O o => (rel O o _ _ _).1 (by
    have o' : aux_sym_10287 aux_sym_7787 O := o.aux_decl_44
    have := hM O o' a 1 one_ne_zero (.inr (by
      rw [map_one, one_pow, one_pow]
      exact ⟨aux_sym_2363 t o'.2 o.2 _ _ fun x hx => (rel O o _ _ _).2 (aux_sym_6506.1 (h_step_731 (subset_span hx)) O o),
        aux_sym_7674 t o'.2 o.2 _ fun x hx => (rel O o _ _ _).2 (aux_sym_6506.1 (aux_sym_9436 (subset_span hx)) O o)⟩)) g hg
    rwa [map_one] at this)
  unfold aux_sym_995 aux_sym_2678
  unfold AuxNs5267.aux_sym_9203.aux_sym_8606 at aux_sym_1573
  filter_upwards [aux_sym_1573, (aux_sym_6199 W hW aux_sym_7787 R).1, (aux_sym_6199 W hW aux_sym_7787 Ω).1, (aux_sym_6815 W hW Ω R).2 τ t D₀ (aux_sym_53 f₀), prime_eventually_lem, ((aux_sym_6199 W hW aux_sym_7787 R).2.2.2 _ _ (f1 (card τ * s)) f2).1,
    ((aux_sym_6199 W hW aux_sym_7787 R).2.2.2 _ _ (f1 (card τ * (r + 1))) (fg_span aux_sym_10434)).1, eventually_eq_lem_48 aux_sym_6199 hW aux_sym_7787 aux_sym_3610 (card τ * s), eventually_eq_lem_48 aux_sym_6199 hW aux_sym_7787 aux_sym_3610 (card τ * (r + 1)),
    eventually_eq_lem_48 aux_sym_6199 hW aux_sym_7787 aux_sym_6865 a, (aux_sym_6199 W hW aux_sym_7787 R).2.2.1 _ aux_sym_10434, (aux_sym_6199 W hW Ω R).2.2.1 _ aux_sym_6865, (aux_sym_6199 W hW Ω R).2.2.1 _ aux_sym_10434] with p aux_sym_1573 aux_sym_9003 aux_sym_6212 f2 hp aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089 aux_sym_4226 c1 c2 _ C j hC hj g hg
  obtain ⟨⟨_⟩, _, _⟩ := aux_sym_9003
  obtain ⟨⟨_⟩, -⟩ := aux_sym_6212
  obtain ⟨E, f2, -⟩ := f2
  obtain ⟨C₀, hC₀⟩ := aux_sym_646 p _ _ τ _ E hp f2
  have e1 : aux_sym_4713 (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) ∘ aux_sym_4713 _ ∘ t)) := by
    rw [image_insert_eq, aux_eq_lem_8509, ← range_comp]
    exact congrArg (fun f => insert 1 (range f)) (funext fun l => (alg_hom_eq_lem_127 _ _).symm)
  rw [c1.1, c2.1] at hg
  refine aux_sym_9017.AuxNs6253.mem_of_submodule_alg_hom_lem (k := aux_sym_5292 (W aux_sym_7787 p)) p C hC.lin (aux_sym_4713 _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
  obtain ⟨x', hx', e⟩ := aux_sym_1573 C hC j (r + 1) (Finset.mem_singleton_self _) hj x (by
    rw [aux_sym_8407.1, aux_sym_6691.1, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226.1, aux_sym_2347, e1, ← hj]
    exact hx)
  exact subset_span ⟨x', aux_sym_7961 x' hx', e⟩
theorem aux_sym_10871 (hW : aux_sym_22 W) (t : τ → Ω) {M 𝒦 B : Submodule aux_sym_7787 L} (aux_sym_6060 : M.FG) (h_step_7539 : 𝒦.FG) (hB : B = span aux_sym_7787 (insert 1 (range (algebraMap Ω L ∘ t)))) (s q r a : ℕ) :
    ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W aux_sym_7787 p) (W L p)] [aux_sym_9773 (W Ω p) (W L p)] j, p = s * j + (r + 1) → aux_sym_2528 (W aux_sym_7787 p) (W L p) (M ^ a * B ^ (q * s)) ^ j * aux_sym_2528 _ _ (𝒦 * B ^ (q * r)) =
      span (aux_sym_5292 (W aux_sym_7787 p)) (insert 1 (range (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W L p)) ∘ aux_sym_4713 _ ∘ t))) ^ (q * (p - 1)) * (aux_sym_2528 _ _ M ^ (a * j) * aux_sym_2528 _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have aux_sym_10569 : B.FG := hB ▸ fg_span f
  filter_upwards [((aux_sym_6199 W hW aux_sym_7787 L).2.2.2 _ _ (aux_sym_6060.pow a) (aux_sym_10569.pow (q * s))).1, ((aux_sym_6199 W hW aux_sym_7787 L).2.2.2 _ _ h_step_7539 (aux_sym_10569.pow (q * r))).1, eventually_eq_of_submodule_lem hW aux_sym_6060 a, eventually_eq_of_submodule_lem hW aux_sym_10569 (q * s),
    eventually_eq_of_submodule_lem hW aux_sym_10569 (q * r), (aux_sym_6199 W hW aux_sym_7787 L).2.2.1 _ f] with p a1 a2 aux_sym_8407 aux_sym_6691 aux_sym_5404 c _ _ j hp
  have e1 : p - 1 = s * j + r := Nat.sub_eq_of_eq_add hp
  have aux_sym_7858 : aux_sym_2528 (W aux_sym_7787 p) (W L p) B = span (aux_sym_5292 (W aux_sym_7787 p)) (insert 1 (range (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W L p)) ∘ aux_sym_4713 _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, aux_eq_lem_8509, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (alg_hom_eq_lem_127 _ _).symm)
  rw [e1, a1.1, a2.1, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_7858]
  exact aux_sym_7377 _ _ _ _ _ _ _ _
theorem aux_sym_62 (aux_sym_8058 : submoduleAlgHomCardDef) (lim : AuxNs5132) (hW : aux_sym_22 W) {D₀ D₁ D₂} (f₀ : AuxStruct153 (k := aux_sym_7787) t D₀) (f₁ : AuxStruct153 (k := aux_sym_7787) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : AuxStruct153 (k := aux_sym_7787) (Z t y ι) D₂) (un : ∀ D, AuxStruct153 (k := aux_sym_7787) (Z t y ι) D → D = D₂) {U K V : Submodule Ω R} {M 𝒦 : Submodule aux_sym_7787 L} (fU : U.FG) (aux_sym_4889 : K.FG) (aux_sym_3082 : V.FG)
    (aux_sym_6060 : M.FG) (h_step_7539 : 𝒦.FG) {s r a c l : ℕ} (s0 : 0 < s) {b : Fin l → Ω} (hb : range t ⊆ range b) (cl : aux_sym_995 W t y s r a U K V) (h_step_45517 : span Ω (𝒦 : Set L) = pm ι K)
    (h_step_28793 : ∀ g ∈ 𝒦, aux_sym_8606 aux_sym_7787 t y ι ((r + 1) * a + 1) c b g) (hM : ∀ g ∈ M, aux_sym_8606 aux_sym_7787 t y ι s ((card τ + 1) * s) b g ∧ g ∈ pm ι U) : ∃ M' : Submodule aux_sym_7787 L, M'.FG ∧
      (∀ g ∈ M', aux_sym_8606 aux_sym_7787 t y ι (a + 1) ((card τ + 1) * (a + 1)) b g ∧ g ∈ pm ι V) ∧ aux_sym_2678 W t y s r fun p _ C j => ∀ G : Set R, (∀ g ∈ G, g ∈ W R p) →
        ∀ F ≤ aux_sym_2528 (W Ω p) (W R p) V, AuxNs3403 p (aux_sym_4713 _ ∘ y) C (span _ (aux_sym_4713 (W R p) '' G) ^ (a * j) * aux_sym_2528 _ _ K) F → AuxNs4273 W ι p G M → AuxNs4273 W ι p (aux_decl_159 W V p F) M' := by
  obtain ⟨B, hB⟩ : ∃ B, B = span aux_sym_7787 (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  have aux_sym_10569 : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have ke := aux_sym_10871 hW t aux_sym_6060 h_step_7539 hB s (card τ) r a
  have cr := aux_sym_1814 aux_sym_8058 hW f₀ f₁ f₂
  obtain ⟨M', h_step_28312, h_step_34016, aux_sym_6281, val⟩ := lim W hW L _ (Z t y ι) s (r + 1) _ _ s0 ((aux_sym_6060.pow a).mul (aux_sym_10569.pow (card τ * s))) (h_step_7539.mul (aux_sym_10569.pow (card τ * r))) D₂ f₂
  unfold aux_sym_995 aux_sym_2678 at cl
  unfold aux_sym_2678
  have h_step_731 := aux_sym_6281 Ω (pm ι V) (prod_mem_of_submodule_finset_lem_2 Finset.univ fun i => aux_sym_3082.map (ι i).toLinearMap) (by
    unfold AuxNs5267.aux_sym_9203.aux_sym_8606
    filter_upwards [eventually_nonempty_lem Ω R L hW, hom ι hW, cr, ke, cl, alg_hom_eventually_eq_of_submodule_lem ι hW aux_sym_3082, alg_hom_eventually_eq_of_submodule_lem ι hW fU, alg_hom_eventually_eq_of_submodule_lem ι hW aux_sym_4889, eventually_eq_of_submodule_lem_2 Ω hW h_step_7539] with p o hm cr ke cl bV h_step_5063 aux_sym_9925 aux_sym_3409 _ C' hC' j r' hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    rw [Finset.mem_singleton.1 hr] at hp
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := aux_sym_8248 (W aux_sym_7787 p) (W Ω p) (W L p)
    have u := (sec ι' h C C' hC hC' _ _ (cl C j hC hp)).1 g (aux_sym_216 ι' (aux_sym_4713 _ ∘ t) (M := aux_sym_2528 (W aux_sym_7787 p) (W L p) M)
      ((span_le.2 fun a x => by
        obtain ⟨g, a1, a2, a3⟩ := aux_iff_lem_1205.1 x
        exact aux_iff_lem_1205.2 ⟨g, (hM g a1).2, a2, a3⟩).trans (h_step_5063 ι' h).le) (Eq.trans aux_sym_3409 (by rw [h_step_45517]; exact aux_sym_9925 ι' h)) ((ke j hp).le hg))
    obtain ⟨g', a1, -, a2⟩ := aux_iff_lem_1205.1 ((bV ι' h).ge u)
    exact ⟨g', a1, a2⟩)
  refine ⟨M', h_step_28312, fun g hg => ⟨fun D aux_sym_9992 O aux_sym_8177 => ?_, h_step_731 hg⟩, ?_⟩
  · rw [un D aux_sym_9992]
    refine aux_sym_5331 aux_sym_8177.2 (b := algebraMap Ω L ∘ b) ?_ hB s0 (fun g x => (hM g x).1 D₂ f₂ O aux_sym_8177) (fun g x => h_step_28793 g x D₂ f₂ O aux_sym_8177) fun β aux_sym_3389 h => val O aux_sym_8177 a β aux_sym_3389 h g hg
    rw [range_comp, range_comp]
    exact image_mono hb
  · unfold AuxNs5267.aux_sym_9203.aux_sym_8606 at h_step_34016
    filter_upwards [eventually_nonempty_lem Ω R L hW, hom ι hW, cr, ke, alg_hom_eventually_eq_of_submodule_lem ι hW aux_sym_4889, eventually_eq_of_submodule_lem_2 Ω hW h_step_7539, h_step_34016] with p o hm cr ke aux_sym_9925 aux_sym_3409 aux_sym_7426 _ C j hC hp G hG F lF on sp _ T hT
    obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
    obtain ⟨ι', h, h'⟩ := hm
    obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
    have := aux_sym_8248 (W aux_sym_7787 p) (W Ω p) (W L p)
    obtain rfl : T = pm ι' F := hT.trans (prod_eq_of_submodule_alg_hom_lem h h' lF)
    have h_step_37178 := aux_sym_8210 ι' (aux_sym_4713 (W R p)) (fun g => aux_sym_4713 (W L p) (∏ i, ι i (g i))) (G := G) fun g q =>
      (prod_eq_lem_56 _ fun i => h' i _ (hG _ (q i))).trans (Finset.prod_congr rfl fun i _ => (h i _).symm)
    obtain ⟨E, hE⟩ : ∃ E, E = span (aux_sym_5292 (W Ω p)) (aux_sym_4713 (W R p) '' G) := ⟨_, rfl⟩
    rw [← hE] at on h_step_37178
    obtain ⟨M₀, l₀, e₀⟩ : ∃ M₀ ≤ aux_sym_2528 (W aux_sym_7787 p) (W L p) M, span (aux_sym_5292 (W Ω p)) (M₀ : Set (aux_sym_5292 (W L p))) = pm ι' E :=
      ⟨(pm ι' E).restrictScalars _ ⊓ aux_sym_2528 _ _ M, inf_le_right, le_antisymm (span_le.2 fun _ a => a.1)
        ((sp (pm ι' E) h_step_37178.symm).trans (span_mono fun a x => ⟨x.1, subset_span x.2⟩))⟩
    have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (M₀ ^ (a * j) * aux_sym_2528 _ _ 𝒦) on.2 (by rw [submodule_eq_lem_33, e₀, aux_sym_3409, h_step_45517, aux_sym_9925 ι' h, eq_of_submodule_lem_52])
    refine e1.ge.trans (span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), aux_sym_7426 C' hC' j _ (Finset.mem_singleton_self _) hp g
      ((ke j hp).ge (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' l₀ _) le_rfl) hg))⟩
theorem aux_decl_371 (hW : aux_sym_22 W) {z : Option κ → R} {D₀ D₁ D₃} (f₀ : AuxStruct153 (k := aux_sym_7787) t D₀) (f₁ : AuxStruct153 (k := aux_sym_7787) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₃ : AuxStruct153 (k := aux_sym_7787) (Sum.elim (algebraMap Ω R ∘ t) (z ∘ some)) D₃) {U V : Submodule Ω R} {K : ℕ → Submodule Ω R} (fU : U.FG) (aux_sym_3082 : V.FG) {n s a N J : ℕ}
    (lt : Module.finrank Ω V < n) (aux_sym_4889 : ∀ i ≤ n, K i ≠ ⊥) (ch : AuxNs423 (D₁ <| .inl ·) (U ^ a) K n) {ρ : R} (r : ρ ≠ 0) (s0 : 0 < s) (aux_sym_5952 : (card κ + 2) * s ≤ J * a)
    (cl : ∀ i : Fin (n + 1), aux_sym_995 W t y s (s * (N + i)) a U (K i) V) : aux_sym_2678 W t y s 0 fun p _ C _ => ∀ G ≤ aux_sym_2528 (W Ω p) (W R p) U,
      aux_sym_2528 (W Ω p) (W R p) (span Ω (insert 1 (range z)) ^ J * span Ω {ρ}) ≤ G → ∃ (i : Fin (n + 1)) (j : ℕ), p = s * j + (s * (N + i) + 1) ∧ ∃ F ≤ aux_sym_2528 (W Ω p) (W R p) V,
        AuxNs3403 p (aux_sym_4713 _ ∘ y) C (G ^ (a * j) * aux_sym_2528 _ _ (K i)) F ∧ ∃ h ≠ 0, ∀ x ∈ insert 1 (range (aux_sym_4713 (W R p) ∘ z)), h * x ∈ F := by
  have := Module.Finite.iff_fg.2 aux_sym_3082
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  choose η h_step_17050 h_step_25330 using fun i : Fin (n + 1) => (Submodule.ne_bot_iff _).1 (aux_sym_4889 i i.is_le)
  have aux_sym_4598 := (finite_range z).insert 1
  unfold aux_sym_995 aux_sym_2678 at cl
  unfold aux_sym_2678
  filter_upwards [eventually_all.2 cl, (aux_sym_6199 W hW aux_sym_7787 Ω).1, (aux_sym_6199 W hW aux_sym_7787 R).1, prime_eventually_lem, (aux_sym_6815 W hW Ω R).2 τ t D₀ (aux_sym_53 f₀), (aux_sym_6815 W hW R R).2 _ _ D₁ (aux_sym_53 f₁),
    (aux_sym_6815 W hW R R).2 _ _ D₃ (aux_sym_53 f₃), (aux_sym_6199 W hW Ω R).2.2.1 _ (finite_range g), eventually_prod_eq_of_submodule_lem aux_sym_6199 hW (Finset.range a) fun _ => fU, eventually_all.2 fun i => nz hW (h_step_25330 i), nz hW r,
    of_submodule_lem_8 hW (fg_span (R := Ω) aux_sym_4598) (fg_span_singleton ρ) J, (aux_sym_6199 W hW Ω R).2.2.1 _ aux_sym_4598, (aux_sym_6199 W hW Ω R).2.2.1 _ (finite_singleton ρ),
    (eventually_ge_atTop ((card κ + 2) * (s * (N + n) + 1))).filter_mono (inf_le_left : aux_sym_8188 ≤ atTop)] with p c1 aux_sym_9003 aux_sym_6212 pp aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_5862 h_step_5063 h_step_55537 h_step_19978 aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_6360 _ C j hC hp G aux_sym_6553 h_step_45353
  replace c1 := fun i j => c1 i C j hC
  have lin := hC.lin
  obtain ⟨⟨_⟩, _, _⟩ := aux_sym_9003
  obtain ⟨⟨_⟩, -⟩ := aux_sym_6212
  obtain ⟨E₀, g₀, -⟩ := aux_sym_5336
  obtain ⟨Δ, f, hΔ⟩ := aux_sym_5555
  obtain ⟨h_step_20584, g₃, -⟩ := aux_sym_3657
  obtain ⟨C₃, h_step_28926⟩ := aux_sym_646 p (aux_sym_5292 (W aux_sym_7787 p)) _ _ _ h_step_20584 pp g₃
  have := aux_sym_8248 (W aux_sym_7787 p) (W Ω p) (W R p)
  have aux_sym_3994 : ∀ y : κ → R, aux_sym_4713 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) ∘ aux_sym_4713 (W Ω p) ∘ t) (aux_sym_4713 (W R p) ∘ y) := fun y => funext fun i => by
    rcases i with i | i
    exacts [(alg_hom_eq_lem_127 _ _).symm, rfl]
  rw [aux_sym_3994] at f hC h_step_28926
  have aux_sym_10544 : aux_sym_2528 (W Ω p) (W R p) V = span _ (range (aux_sym_4713 (W R p) ∘ g)) :=
    (congrArg (aux_sym_2528 (W Ω p) (W R p)) hg.symm).trans (aux_sym_5862.1.trans (congrArg (span _) (range_comp _ _).symm))
  have aux_sym_9404 : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → aux_sym_4713 _ a * aux_sym_4713 _ b ∈ aux_sym_2528 (W Ω p) (W R p) U := fun p q h => subset_span ⟨_, h, aux_eq_lem_8291 p q⟩
  have h_step_26271 := h_step_5063
  rw [Finset.prod_const, Finset.prod_const, Finset.card_range] at h_step_26271
  rw [aux_sym_8407, aux_sym_6691.1, aux_sym_5404.1, image_singleton, image_insert_eq, aux_eq_lem_8509, ← range_comp] at h_step_45353
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show N + n ≤ j from Nat.le_of_mul_le_mul_left
    (Nat.le_of_add_le_add_right (((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans aux_sym_6360).trans_eq hp)) s0)
  have pi : ∀ i ≤ n, p = s * (j + n - i) + (s * (N + i) + 1) := fun i hi => by
    rw [← add_assoc, ← mul_add, show j + n - i + (N + i) = j + (N + n) by omega]
    exact hp
  obtain ⟨x1, aux_sym_9368⟩ := AuxNs2028.AuxNs6253.aux_sym_3421 p (aux_sym_5292 (W aux_sym_7787 p)) (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) τ κ _ _ E₀ Δ C pp g₀ f hC
  obtain ⟨i, hi, F, lF, on⟩ := aux_sym_9368 (G ^ a) (aux_sym_2528 _ _ V) (fun i => aux_sym_2528 _ _ (K i)) n (j + n) (by rw [aux_sym_10544]; exact fg_span (finite_range _))
    (by rw [aux_sym_10544]; exact ((finrank_range_le_card (aux_sym_4713 (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt) le_add_self (fun i hi v aux_sym_6589 η hη => by
      obtain ⟨v, v1, v2, rfl⟩ := aux_iff_lem_1205.1 (h_step_26271.ge (pow_le_pow_left' aux_sym_6553 a aux_sym_6589))
      obtain ⟨η, e1, e2, rfl⟩ := aux_iff_lem_1205.1 hη
      obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
      refine ⟨aux_sym_9404 v2 e2 a1, fun a => ?_⟩
      beta_reduce
      rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
      exact ⟨aux_sym_9404 (hΔ _ v v2).1 e2 (a2 a).1, aux_sym_9404 v2 (hΔ _ η e2).1 (a2 a).2⟩) fun i hi g hg => c1 ⟨i, Nat.lt_succ_of_le hi⟩ _ (pi i hi) g
        (mul_le_mul' ((pow_mul G _ _).ge.trans (pow_le_pow_left' aux_sym_6553 _)) le_rfl hg)
  beta_reduce at on
  rw [← pow_mul] at on
  obtain ⟨_, _, u0⟩ := x1 1 one_ne_zero
  obtain ⟨c, α, h0⟩ := prod_ne_zero_of_alg_hom_sum_lem C lin h_step_28926.gen u0 (mul_ne_zero (pow_ne_zero (a * (j + n - i)) h_step_19978) (h_step_55537 ⟨i, Nat.lt_succ_of_le hi⟩))
  exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, _, pi i hi, F, lF, on, _, h0, aux_sym_260 C lin _ h_step_45353 (aux_lem_17852 (pi i hi) ((Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hi N)))).trans aux_sym_6360) aux_sym_5952) (show _ ∈ aux_sym_2528 (W Ω p) (W R p) (K i) from subset_span ⟨_, h_step_17050 ⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩) on.1 c α⟩
end AuxNs2186.AuxNs3711.V
