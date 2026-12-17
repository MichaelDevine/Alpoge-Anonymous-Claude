import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly114
import Proofs.Derivation.DerivationFinrankSubmodule3
import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleLe5
import Proofs.IntermediateField.IntermediateFieldDerivationMatrix2

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs3711.V
open aux_sym_10583 Submodule Set Filter aux_sym_9017 aux_sym_9017.AuxNs5053
open Fintype (card)
open AuxNs2186.V (aux_sym_262 aux_sym_4881)
open AuxNs5267.aux_sym_2504 (AuxNs720 aux_sym_8188 aux_sym_4713 aux_sym_9773 aux_sym_2528 aux_sym_646)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22 aux_sym_6199 aux_sym_6815)
open AuxNs5267.aux_sym_9203.aux_sym_10644 (aux_iff_lem_1205)
open AuxNs5267.aux_sym_9203.aux_sym_3759 (prime_eventually_lem)
open AuxNs5946 (aux_sym_7787)
def aux_sym_1862 {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra aux_sym_7787 Ω] [Algebra Ω R] [Algebra aux_sym_7787 R] [Fintype τ] [Fintype κ] [DecidableEq τ] [DecidableEq κ]
    (W : aux_sym_7879 aux_sym_7787) (t : τ → Ω) (y : κ → R) (z : Option κ → R) (s a N n : ℕ) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) (F₀ : ℕ → Set R) (p : ℕ) (G : Set R) : Prop :=
  ∃ (_ : aux_sym_9773 (W Ω p) (W R p)) (C : _) (j : ℕ) (i : Fin (n + 1)) (F : Submodule (AuxNs5267.aux_sym_2504.aux_sym_5292 (W Ω p)) (AuxNs5267.aux_sym_2504.aux_sym_5292 (W R p))), AuxNs720 p (aux_sym_4713 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C ∧
    p = s * j + (s * (N + i) + 1) ∧ F ≤ aux_sym_2528 (W Ω p) (W R p) V ∧ aux_sym_9017.AuxNs3403 p (aux_sym_4713 _ ∘ y) C (span _ (aux_sym_4713 (W R p) '' F₀ p) ^ (a * j) * aux_sym_2528 _ _ (K i)) F ∧
      (∃ h ≠ 0, ∀ x ∈ insert 1 (range (aux_sym_4713 (W R p) ∘ z)), h * x ∈ F) ∧ G = aux_sym_9017.aux_decl_159 W V p F
theorem aux_sym_2028 (aux_sym_2042 : AuxNs2186.V.auxDef_12381) (aux_sym_5615 : AuxNs2186.V.auxDef_11148) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1168 : aux_sym_9017.auxDef_3761) (pow : aux_sym_9017.auxDef_12860) (aux_sym_5807 : aux_sym_9017.AuxNs4880) (aux_sym_8551 : aux_sym_9017.auxDef_13503) (cert : aux_sym_9017.cardDef_131) (init : aux_sym_9017.cardProdDef) (aux_sym_8058 : aux_sym_9017.submoduleAlgHomCardDef)
    (lim : aux_sym_9017.AuxNs5132) : AuxNs2186.V.auxDef_4074 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_24963 tb aux_sym_10730 aux_sym_3431 gt W hW z l aux_sym_7933 g aux_sym_6713 aux_sym_3795 hg
  have := aux_sym_7755 aux_sym_7787 Ω
  have aux_sym_10732 := AuxNs15.trans h_step_24963 aux_sym_10730.fg
  have := aux_sym_5923 h_step_24963
  have := aux_sym_5923 aux_sym_10732
  obtain ⟨D₀, f₀, -⟩ := (aux_sym_7649 aux_sym_7787 Ω h_step_24963 τ t tb).1
  obtain ⟨D₁, f₁, -⟩ := (aux_sym_7649 aux_sym_7787 R aux_sym_10732 _ _ (alg_hom_lem_93 tb aux_sym_10730.tb)).1
  obtain ⟨D₃, f₃, -⟩ := (aux_sym_7649 aux_sym_7787 R aux_sym_10732 _ _ aux_sym_3795).1
  have rel := (aux_sym_1168 aux_sym_7787 Ω R (τ ⊕ κ) κ _ D₁ D Function.Embedding.inr f₁ aux_sym_10730 (Sum.forall.2 ⟨fun i _ => ⟨t i, rfl⟩, fun i h => absurd ⟨i, rfl⟩ h⟩)).2
  have aux_sym_638 : range (aux_sym_262 t) = range t := (Fintype.equivFin τ).symm.surjective.range_comp t
  have al : Algebra.IsAlgebraic (IntermediateField.adjoin aux_sym_7787 (range (aux_sym_262 t))) Ω := aux_sym_638 ▸ tb.isAlgebraic_field
  obtain ⟨e, h⟩ := aux_sym_2042 Ω R aux_sym_10730.fg κ y D aux_sym_10730 (Option κ) z l aux_sym_7933 g aux_sym_6713 gt hg
  obtain ⟨M, x, θ, N₀, aux_sym_5355, aux_sym_6799⟩ := h (e + 1)
  have aux_sym_5952 := aux_sym_8321 (card κ) e l
  generalize (card κ + 2) ^ 2 * (l + 1) = a at aux_sym_5952 ⊢
  generalize e + l * (e + 1) = e' at aux_sym_5952 aux_sym_5355
  obtain ⟨s, hs, F₀, ⟨aux_sym_10862, aux_sym_7356⟩, hF⟩ : ∃ s, s = e' * (card κ + 2) + 1 ∧ ∃ F, aux_sym_4881 W t y D s s F ∧ ∀ p, ∀ g ∈ span Ω {θ ^ (card κ + 2)} * aux_sym_251 Ω x, g ∈ W R p → g ∈ F p :=
    ⟨_, rfl, aux_sym_5615 Ω R τ κ t y D h_step_24963 tb aux_sym_10730 aux_sym_3431 gt W hW M x θ e' N₀ aux_sym_5355⟩
  rw [← hs] at aux_sym_5952
  have s1 : 1 < s := hs ▸ Nat.succ_lt_succ (Nat.mul_pos aux_sym_5355.pos (Nat.succ_pos _))
  have s0 := zero_lt_one.trans s1
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.succ_pos _) s0).trans_le aux_sym_5952)
  have fU := (aux_sym_8551 Ω R aux_sym_10730.fg κ y D aux_sym_10730 s).1
  have aux_sym_3082 := (aux_sym_8551 Ω R aux_sym_10730.fg κ y D aux_sym_10730 (a + 1)).1
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank Ω (aux_sym_4644 D (a + 1)) < n := ⟨_, Nat.lt_add_one _⟩
  obtain ⟨l', K, ch, hK⟩ := aux_sym_1457 aux_sym_10730 aux_sym_5355 (fun a => (D₁ (.inl a)).restrictScalars ℤ) (fun a c => ⟨_, ((f₀.aux_sym_363 f₁ c).1 a).symm⟩) (fU.pow a) (Nat.mul_pos s0 a0) n (a + 1)
  have wt : ∀ i, e' * (s * a * l') + (i * (s * a) + (a + 1)) = (s * (e' * l' + i) + 1) * a + 1 := fun i => by ring
  have aux_sym_4889 : ∀ i : Fin (n + 1), (K i).FG := fun i => (aux_lem_9380 _ x θ _ _).of_le (hK i i.is_le).2.2
  have cl : ∀ i : Fin (n + 1), aux_sym_995 W t y s (s * (e' * l' + i)) a (aux_sym_4644 D s) (K i) (aux_sym_4644 D (a + 1)) := fun i => aux_sym_9845 lim hW f₀ f₁ rel s0 fU (aux_sym_4889 i) le_rfl fun g q => by
    rw [← wt]
    exact aux_sym_6506.2 ((cert Ω R aux_sym_10730.fg κ y D aux_sym_10730 M x θ e' N₀ aux_sym_5355).2 _ _ (hK i i.is_le).2.1 g ((hK i i.is_le).2.2 q))
  choose h_step_55577 aux_sym_9925 h_step_28072 aux_sym_8570 aux_sym_9204 _ hK' using fun i : Fin (n + 1) => init aux_sym_7787 Ω R τ κ t y D h_step_24963 tb aux_sym_10730 aux_sym_3431 gt M x θ e' N₀ aux_sym_5355 _ _ (hK i i.is_le).2.1 _ (hK i i.is_le).2.2
  have ev := aux_decl_371 hW f₀ f₁ f₃ fU aux_sym_3082 hn (fun i l => (hK i l).1) ch (pow_ne_zero (card κ + 2) aux_sym_5355.ne) s0 aux_sym_5952 cl
  generalize e' * l' = N at wt cl ev
  have key : ∀ p, ∃ G : Set R, (∀ g ∈ G, g ∈ aux_sym_4644 D (a + 1) ∧ g ∈ W R p) ∧ ((∃ G, aux_sym_1862 W t y z s a N n (aux_sym_4644 D (a + 1)) K F₀ p G) → aux_sym_1862 W t y z s a N n (aux_sym_4644 D (a + 1)) K F₀ p G) := fun p => by
    by_cases q : ∃ G, aux_sym_1862 W t y z s a N n (aux_sym_4644 D (a + 1)) K F₀ p G
    · obtain ⟨G, q⟩ := q
      refine ⟨G, ?_, fun _ => q⟩
      obtain ⟨_, C, j, i, F, -, -, -, -, -, rfl⟩ := q
      exact fun g a => ⟨a.1, a.2.1⟩
    · exact ⟨∅, fun g a => a.elim, fun a => (q a).elim⟩
  choose G hG tg using key
  have ex : ∀ᶠ p in aux_sym_8188, p % s = 1 → aux_sym_1862 W t y z s a N n (aux_sym_4644 D (a + 1)) K F₀ p (G p) := by
    unfold aux_sym_2678 at ev
    filter_upwards [ev, (aux_sym_6199 W hW Ω R).1, (aux_sym_6199 W hW aux_sym_7787 R).1, (aux_sym_6815 W hW R R).2 _ _ D₁ (aux_sym_53 f₁), prime_eventually_lem] with p u ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp q
    obtain ⟨E, f, -⟩ := c
    obtain ⟨C, hC⟩ := aux_sym_646 p (AuxNs5267.aux_sym_2504.aux_sym_5292 (W aux_sym_7787 p)) _ _ _ E pp f
    have e1 : p = s * (p / s) + 1 := q ▸ (Nat.div_add_mod p s).symm
    obtain ⟨i, j, u0, F, u1, aux_sym_8753, aux_sym_10939⟩ := u C _ hC e1 (span _ (aux_sym_4713 (W R p) '' F₀ p)) (span_mono (image_mono fun g m => (aux_sym_10862 p g m).1)) fun b m => by
      obtain ⟨g, g1, g2, rfl⟩ := aux_iff_lem_1205.1 m
      exact subset_span ⟨g, hF p g (((mul_comm _ _).trans_le (mul_le_mul' le_rfl aux_sym_6799)) g1) g2, rfl⟩
    exact tg p ⟨_, _, C, j, i, F, hC, u0, u1, aux_sym_8753, aux_sym_10939, rfl⟩
  refine ⟨s, s1, G, ⟨hG, fun I _ _ L _ _ _ _ ι aux_sym_9569 => ?_⟩, ex.mono fun p q pm => ?_⟩
  swap
  · obtain ⟨_, C, j, i, F, -, -, l, -, ⟨u, u0, hu⟩, e⟩ := q pm
    have aux_sym_4565 : ∀ x ∈ F, ∃ g ∈ G p, aux_sym_4713 (W R p) g = x := fun x hx => by
      obtain ⟨g, g1, g2, rfl⟩ := aux_iff_lem_1205.1 (l hx)
      exact ⟨g, e.ge ⟨g1, g2, hx⟩, rfl⟩
    obtain ⟨g, g1, g2⟩ := aux_sym_4565 _ (hu 1 (.inl rfl))
    rw [mul_one] at g2
    subst g2
    exact ⟨g, g1, u0, fun i => aux_sym_4565 _ (hu _ (.inr ⟨i, rfl⟩))⟩
  obtain ⟨fL, -, -, h_step_43351, -⟩ := pow.2 Ω R aux_sym_10730.fg aux_sym_3431 L I ι aux_sym_9569
  replace fL := AuxNs15.trans h_step_24963 fL
  have := aux_sym_5923 fL
  obtain ⟨⟨D₂, f₂, un⟩, -⟩ := aux_sym_7649 aux_sym_7787 L fL _ (Z t y ι) (alg_hom_lem_93 tb (h_step_43351 κ y aux_sym_10730.tb))
  obtain ⟨M₀, aux_sym_6060, hM, aux_sym_7584⟩ := aux_sym_7356 I L ι aux_sym_9569
  have : ∀ i : Fin (n + 1), ∃ (U : Submodule aux_sym_7787 L) (c : ℕ), U.FG ∧ span Ω (U : Set L) = pm ι (K i) ∧ ∀ g ∈ U, aux_sym_8606 aux_sym_7787 t y ι ((s * (N + i) + 1) * a + 1) c (aux_sym_262 t) g := fun i => by
    obtain ⟨c, q⟩ := hK' i I
    obtain ⟨U, c', u1, aux_sym_8753, aux_sym_10939⟩ := AuxNs2186.AuxNs993.V.aux_decl_173 aux_sym_5807 (aux_sym_262 t) al (q L ι aux_sym_9569)
    rw [wt] at aux_sym_10939
    exact ⟨U, c', u1, by rw [aux_sym_8753, aux_eq_lem_9957, aux_sym_9204], aux_sym_10939⟩
  choose 𝒦 c aux_sym_5336 aux_sym_5555 aux_sym_3657 using this
  choose M' a1 a2 a3 using fun i => aux_sym_62 aux_sym_8058 lim hW f₀ f₁ f₂ un fU (aux_sym_4889 i) aux_sym_3082 aux_sym_6060 (aux_sym_5336 i) s0 aux_sym_638.ge (cl i) (aux_sym_5555 i) (aux_sym_3657 i) hM
  refine ⟨⨆ i, M' i, fg_iSup _ a1, fun g hg => ?_, ?_⟩
  · have : ⨆ i, M' i ≤ submoduleAlgHomIInfDef aux_sym_7787 (a + 1) t y ι ((card τ + 1) * (a + 1)) (aux_sym_262 t) ⊓ (pm ι (aux_sym_4644 D (a + 1))).restrictScalars aux_sym_7787 :=
      iSup_le fun i g x => ⟨aux_iff_lem_545.2 (a2 i g x).1, (a2 i g x).2⟩
    exact ⟨aux_iff_lem_545.1 (this hg).1, (this hg).2⟩
  · unfold aux_sym_2678 at a3
    filter_upwards [eventually_all.2 a3, ex, aux_sym_7584] with p u q aux_sym_7584 pm _ T hT
    obtain ⟨_, C, j, i, F, c1, c2, aux_sym_10146, aux_sym_10046, -, e⟩ := q pm
    rw [e] at hT
    exact (u i C j c1 c2 (F₀ p) (fun g m => (aux_sym_10862 p g m).2) F aux_sym_10146 aux_sym_10046 (aux_sym_7584 pm) T hT).trans (span_mono fun a u => ⟨u.1, u.2.imp fun _ v => ⟨mem_iSup_of_mem _ v.1, v.2⟩⟩)
end AuxNs2186.AuxNs3711.V
