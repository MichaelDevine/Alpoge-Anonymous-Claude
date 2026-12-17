import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly22
import Proofs.IntermediateField.IntermediateFieldValuationDerivation15
import Proofs.General.AuxLemmas26
set_option autoImplicit false

namespace aux_sym_9017.AuxNs572.AuxNs57
open IntermediateField Set AuxNs5267.aux_sym_2504.J aux_sym_10583 Submodule Filter
open AuxNs5267.aux_sym_2504 (aux_sym_2504 AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773 aux_sym_2528 aux_sym_211)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22)
open AuxNs5946 (aux_sym_7787)
theorem aux_sym_5923 {K : Type} [Field K] [Algebra aux_sym_7787 K] (h : AuxNs15 aux_sym_7787 K) : aux_sym_7723 aux_sym_7787 K :=
  { charZero_of_injective_algebraMap (algebraMap aux_sym_7787 K).injective with
    fg := h
    reg := fun _ p => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
noncomputable def aux_sym_2058 {K : Type} [Field K] (V : ValuationSubring K) : V →+* aux_sym_5292 V := IsLocalRing.residue V
theorem aux_decl_167 {K : Type} [Field K] {V : ValuationSubring K} {a : K} (h : a ∈ V) : aux_sym_6687 (aux_sym_2058 V) a (aux_sym_4713 V a) := ⟨h, (dif_pos h : aux_sym_4713 V a = aux_sym_2058 V ⟨a, h⟩).symm⟩
theorem aux_lem_50 {K : Type} [Field K] {V : ValuationSubring K} {a : K} {b : aux_sym_5292 V} (h : aux_sym_6687 (aux_sym_2058 V) a b) : aux_sym_4713 V a = b := (aux_decl_167 h.1).2.symm.trans h.2

theorem aux_sym_606 {W : aux_sym_7879 aux_sym_7787} (red : aux_sym_22 W) {S σ : Type} [Field S] [Algebra aux_sym_7787 S] [aux_sym_7723 aux_sym_7787 S] [Fintype σ] [DecidableEq σ] {w h : σ → S} {Δ : σ → Derivation aux_sym_7787 S S}
    (f : AuxStruct153 w Δ) {A : S} {r : ℕ} {G H N : Submodule aux_sym_7787 S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (aux_sym_1573 : AuxNs5267.aux_sym_9203.aux_sym_8606 W w 1 G {r + 1} (fun _ => H) U)
    (a : A * ∏ j, h j ∈ G) (b : A ^ (r + 1) * (∏ j, h j) ^ r * aux_sym_7980 Δ h ∈ H) : A * aux_sym_7980 Δ h ∈ N := by
  by_cases z : aux_sym_7980 Δ h = 0
  · rw [z, mul_zero]
    exact zero_mem N
  have : aux_sym_7723 aux_sym_7787 aux_sym_7787 := aux_sym_5923 (fg_top_iff.2 inferInstance)
  have : aux_sym_8188.NeBot := frequently_iff_neBot.1 (frequently_atTop.2 Nat.exists_infinite_primes)
  obtain ⟨aux_sym_5336, -, aux_sym_5555, aux_sym_3657⟩ := AuxNs5267.aux_sym_9203.aux_sym_6199 W red aux_sym_7787 S
  have e1 : ∀ᶠ p in aux_sym_8188, p.Prime ∧ r + 1 ≤ p := Eventually.and (mem_inf_of_right (mem_principal_self _)) (mem_inf_of_left (eventually_ge_atTop _))
  obtain ⟨p, ⟨⟨pp, l⟩, ⟨o⟩, _, _⟩, ⟨aux_sym_1323, aux_sym_1492⟩, ⟨aux_sym_4257, aux_sym_9620⟩, m1, aux_sym_1112, aux_sym_9946⟩ := ((e1.and aux_sym_5336).and (((aux_sym_5555 {A * aux_sym_7980 Δ h} (finite_singleton _)).and
    (aux_sym_3657 _ N (fg_span_singleton (A * aux_sym_7980 Δ h)) fN).1).and ((((AuxNs5267.aux_sym_9203.aux_sym_6815 W red S S).2 σ w Δ ⟨f.dual, f.tb.1, (aux_sym_98 f).1, (aux_sym_98 f).2⟩).and aux_sym_1573).and
      ((red.mem S A).and ((eventually_all.2 fun j => red.mem S (h j)).and (red.mem S (aux_sym_7980 Δ h)⁻¹)))))).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l
  obtain ⟨D, fr, d⟩ := aux_sym_4257
  obtain ⟨C, c⟩ := AuxNs5267.aux_sym_2504.aux_sym_646 _ _ _ σ _ D pp fr
  have J : aux_sym_6687 (aux_sym_2058 _) (aux_sym_7980 Δ h) (aux_sym_211 D (aux_sym_4713 (W S (j + (r + 1))) ∘ h)) := aux_sym_6687.det fun a b => (aux_decl_167 (d a _ (aux_sym_1112 b)).1).imp fun _ q => q.trans (d a _ (aux_sym_1112 b)).2.symm
  have T : aux_sym_6687 (aux_sym_2058 _) (∏ i, h i) (∏ i, (aux_sym_4713 (W S (j + (r + 1))) ∘ h) i) := aux_sym_6687.aux_decl_100 fun i => aux_decl_167 (aux_sym_1112 i)
  have aux_sym_6704 := J.mul (aux_decl_167 aux_sym_9946)
  rw [mul_inv_cancel₀ z] at aux_sym_6704
  obtain ⟨C', c', e⟩ := AuxNs5267.aux_sym_2504.aux_sym_7737 _ _ _ σ _ D pp fr C _ c (left_ne_zero_of_mul_eq_one (aux_sym_6704.2.symm.trans (map_one _)))
  have aux_sym_2756 : ∀ (X : Submodule aux_sym_7787 S) a b, a ∈ X → aux_sym_6687 (aux_sym_2058 _) a b → b ∈ aux_sym_2528 (W aux_sym_7787 (j + (r + 1))) (W S (j + (r + 1))) X := fun X a b m q =>
    subset_span ⟨a, m, aux_lem_50 q⟩
  have x := aux_sym_9620 C c j _ (Finset.mem_singleton_self _) (by rw [one_mul]) _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (aux_sym_2756 _ _ _ a ((aux_decl_167 m1).mul T)) j)
    (aux_sym_2756 _ _ _ b ((((aux_decl_167 m1).pow (r + 1)).mul (T.pow r)).mul J)))
  have y : C' ((∏ i, (aux_sym_4713 (W S (j + (r + 1))) ∘ h) i) ^ (j + r)) = 1 := (congrArg C' (Finset.prod_pow _ _ _).symm).trans
    ((c'.mon fun _ => ⟨j + r, (j + r).lt_succ_self⟩).trans (ite_eq_left fun _ => rfl))
  rw [show ∀ a T J : aux_sym_5292 (W S (j + (r + 1))), (a * T) ^ j * (a ^ (r + 1) * T ^ r * J) = a ^ (j + (r + 1)) * T ^ (j + r) * J from fun _ _ _ => by ring,
    e, c'.lin, y, mul_one, ← aux_lem_50 ((aux_decl_167 m1).mul J)] at x
  exact aux_sym_1492.2.2 (aux_sym_1323.1.trans_le (span_mono (image_singleton.trans_subset (singleton_subset_iff.2 (image_mono u x))))) (mem_span_singleton_self _)

theorem aux_sym_3140 (aux_sym_1466 : ringHomAlgHomProdDef) (aux_sym_9394 : cardDef_144) (lim : AuxNs5132) (res : AuxNs3175) {L S σ : Type} [Field L] [Field S] [Algebra aux_sym_7787 L] [Algebra aux_sym_7787 S] [Fintype σ] [DecidableEq σ]
    {O : ValuationSubring L} {φ : O →+* S} (aux_sym_6786 : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : aux_sym_7787, aux_sym_6687 φ (algebraMap aux_sym_7787 L c) (algebraMap aux_sym_7787 S c))
    (i : σ) : auxDef_12227 aux_sym_7787 φ i := by
  intro u E w Δ f aux_sym_3308 un hw f' g η A h r hg hη
  obtain ⟨W, red⟩ := AuxNs5267.aux_sym_9203.aux_lem_87 (k := aux_sym_7787)
  have := aux_sym_5923 f.fg
  have := aux_sym_5923 f'.fg
  obtain ⟨M, aux_sym_6060, aux_sym_1573, -, l⟩ := lim W red L σ u 1 (r + 1) _ _ one_pos (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, aux_sym_8300, -⟩ := aux_sym_1466 aux_sym_7787 L f.fg σ O u i aux_sym_3308
  have aux_sym_2887 : ∀ a b, a * b ∈ O → ∀ b' ∈ span aux_sym_7787 {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have h_step_53953 : ∀ m ∈ M, u i * m ∈ O := fun m q => aux_sym_308 aux_sym_9394 f d aux_sym_3308 un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [pow_one, map_inv₀]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1, aux_sym_4680 ⟨u, aux_sym_8300, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      ((one_mul _).trans (pow_zero _)).symm⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := aux_sym_4418 cs aux_sym_6060 h_step_53953
  obtain ⟨m, q, e⟩ := (hN _).1 (aux_sym_606 (A := A) (h := h) (U := aux_decl_375 φ ((u i * ·) '' M)) red f' fN (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, h_step_53953 m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (res W red L σ u 1 (r + 1) _ _ one_pos (fg_span_singleton g) (fg_span_singleton η) S O i φ w M aux_sym_3308 un aux_sym_6786 lo cs hw aux_sym_6060
      (fun b q => one_mul b ▸ aux_sym_2887 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (aux_sym_2887 _ _ hη.1 a p) (h_step_53953 a' p')) aux_sym_1573) (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  refine ⟨m, e, fun U aux_sym_1596 a β h_step_31829 x y => l U aux_sym_1596 a β h_step_31829 (.inr ⟨aux_sym_4680 ?_ aux_sym_1596.2, aux_sym_4680 y aux_sym_1596.2⟩) m q⟩
  rwa [one_mul, pow_one]

end aux_sym_9017.AuxNs572.AuxNs57

theorem aux_sym_9017.AuxNs572.aux_lem_24086 : aux_sym_9017.auxDef_377 := by
  intro aux_sym_7649 aux_sym_1466 _ aux_sym_9394 rel log lim res Ω L S τ κ _ _ _ _ _ _ _ _ _ _ _ _ t y i O φ s y' D Δ fg _ aux_sym_3308 aux_sym_6786 lo cs hs hy f f' M x x' ρ a w c h
  exact aux_sym_9017.AuxNs572.AuxNs57.aux_sym_10407 aux_sym_7649 aux_sym_1466 aux_sym_9394 rel log (aux_sym_9017.AuxNs572.AuxNs57.aux_sym_3140 aux_sym_1466 aux_sym_9394 lim res aux_sym_6786 lo cs _) fg aux_sym_3308 aux_sym_6786 lo cs hs hy f f'
    (fun U => pow_ne_zero a (one_pos.trans_le (le_max_left _ _)).ne') h
