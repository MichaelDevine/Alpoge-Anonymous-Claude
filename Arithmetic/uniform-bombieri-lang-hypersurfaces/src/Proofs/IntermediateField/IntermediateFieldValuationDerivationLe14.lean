import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe20
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly61
import Proofs.IntermediateField.IntermediateFieldValuationDerivation22
set_option autoImplicit false

namespace AuxNs2186.AuxNs2507.C
open IntermediateField Set Submodule Filter aux_sym_9017
open aux_sym_9017.AuxNs572.AuxNs57 (aux_sym_6687 aux_sym_308 aux_sym_4418 aux_sym_4680)
open aux_sym_9017.AuxNs2015 (aux_sym_5923 aux_sym_53 nz aux_sym_9404 aux_le_lem_2151)
open AuxNs5267.aux_sym_2504 (aux_sym_8188 aux_sym_4713 aux_sym_2528 aux_sym_9773)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22 aux_sym_6199 aux_sym_6815)
open AuxNs5267.aux_sym_9203.aux_sym_10644 (aux_eq_zero_lem_2051 aux_lem_12473 aux_eq_lem_8509 aux_eq_lem_8291 aux_eq_lem_5745 aux_iff_lem_1205)
open Fintype (card)
open AuxNs5946 (aux_sym_7787)

theorem le_of_submodule_lem_7 {K K' : Type} [Field K] [Field K'] [Algebra K K'] (W : ValuationSubring K) (W' : ValuationSubring K') [aux_sym_9773 W W'] (U U' : Submodule K K') :
    aux_sym_2528 W W' U * aux_sym_2528 W W' U' ≤ aux_sym_2528 W W' (U * U') := mul_le.2 fun _ a _ b => by
  obtain ⟨g, m, w, rfl⟩ := aux_iff_lem_1205.1 a
  obtain ⟨g', m', w', rfl⟩ := aux_iff_lem_1205.1 b
  rw [← aux_eq_lem_8291 w w']
  exact aux_sym_9404 (Submodule.mul_mem_mul m m')
theorem of_submodule_lem_8 {K K' : Type} [Field K] [Field K'] [Algebra K K'] (W : ValuationSubring K) (W' : ValuationSubring K') [aux_sym_9773 W W'] (U : Submodule K K') (n : ℕ) :
    aux_sym_2528 W W' U ^ n ≤ aux_sym_2528 W W' (U ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_le, ← aux_eq_lem_8509 (W := W')]
    exact aux_sym_9404 (Submodule.one_le.1 le_rfl)
  | succ n q =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul' q le_rfl).trans (le_of_submodule_lem_7 W W' _ _)
theorem eventually_ne_zero_of_submodule_finset_lem {W : aux_sym_7879 aux_sym_7787} (red : aux_sym_22 W) {S : Type} [Field S] [Algebra aux_sym_7787 S] [aux_sym_7723 aux_sym_7787 S] {N : Submodule aux_sym_7787 S} (fN : N.FG) (T : Finset S) :
    ∀ᶠ p in aux_sym_8188, ∀ c ≠ 0, c ∈ aux_sym_4713 (W S p) '' N → (∀ y ∈ T, aux_sym_4713 (W S p) y * c ∈ aux_sym_4713 (W S p) '' N) → ∃ h ∈ N, (∀ y ∈ T, y * h ∈ N) ∧ aux_sym_4713 (W S p) h = c := by
  classical
  have : aux_sym_7723 aux_sym_7787 aux_sym_7787 := aux_sym_5923 (fg_top_iff.2 inferInstance)
  obtain ⟨P, hP⟩ := aux_sym_3763 N
  induction T using Finset.induction_on with
  | empty => exact .of_forall fun p c _ ⟨h, m, e⟩ _ => ⟨h, m, fun _ n => (Finset.notMem_empty _ n).elim, e⟩
  | insert y T _ ih =>
    obtain ⟨U, fU, hU⟩ := aux_sym_60 fN T
    filter_upwards [ih, AuxNs5267.aux_sym_9203.aux_sym_10644.aux_sym_378 red fU (P ∘ₗ LinearMap.mulLeft aux_sym_7787 y), AuxNs5267.aux_sym_9203.aux_sym_10644.aux_sym_378 red ((fN.map (LinearMap.mulLeft aux_sym_7787 y)).sup fN) P, red.mem S y] with p a b d my c c0 m k
    obtain ⟨h, h1, h2, rfl⟩ := a c c0 m fun y' q => k y' (Finset.mem_insert_of_mem q)
    have w : h ∈ W S p := by_contra fun n => c0 (aux_eq_zero_lem_2051 n)
    obtain ⟨n, n1, aux_sym_6544, aux_sym_1186⟩ : ∃ n ∈ N, n ∈ W S p ∧ aux_sym_4713 (W S p) n = aux_sym_4713 (W S p) y * aux_sym_4713 (W S p) h := by
      obtain ⟨n, n1, aux_sym_1186⟩ := k y (Finset.mem_insert_self _ _)
      by_cases o : n ∈ W S p
      · exact ⟨n, n1, o, aux_sym_1186⟩
      · exact ⟨0, zero_mem _, zero_mem _, aux_lem_12473.trans ((aux_eq_zero_lem_2051 o).symm.trans aux_sym_1186)⟩
    have z := (d (y * h - n) (sub_mem (mem_sup_left ⟨h, h1, rfl⟩) (mem_sup_right n1)) (sub_mem (mul_mem my w) aux_sym_6544)).2 (by rw [aux_eq_lem_5745 (mul_mem my w) aux_sym_6544, aux_eq_lem_8291 my w, aux_sym_1186, sub_self])
    rw [map_sub, (hP n).2 n1, sub_zero] at z
    obtain ⟨h', u, z', e⟩ := (b h ((hU h).2 ⟨h1, h2⟩) w).1.2 z
    exact ⟨h', ((hU _).1 u).1, (Finset.forall_mem_insert _ _ _).2 ⟨(hP _).1 z', ((hU _).1 u).2⟩, e⟩

theorem ne_zero_of_derivation_submodule_lem {W : aux_sym_7879 aux_sym_7787} (red : aux_sym_22 W) {S σ ι τ : Type} [Field S] [Algebra aux_sym_7787 S] [aux_sym_7723 aux_sym_7787 S] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {w : σ → S} {Δ : σ → Derivation aux_sym_7787 S S} (f : AuxStruct153 w Δ) {t : ι → S} {z : τ → S} {Δ' : ι ⊕ τ → Derivation aux_sym_7787 S S} (f' : AuxStruct153 (Sum.elim t z) Δ') {s : ℕ} (s0 : 0 < s)
    {G H N : Submodule aux_sym_7787 S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (aux_sym_1573 : AuxNs5267.aux_sym_9203.aux_sym_8606 W w s G {s + 1} (fun _ => H) U) {q y : S} (q0 : q ≠ 0) (aux_sym_3129 : y ≠ 0) (my : y ∈ H)
    (le : span aux_sym_7787 {q} * (span aux_sym_7787 (insert 1 (range t)) ^ (card ι * (2 * s)) * span aux_sym_7787 (insert 1 (range z)) ^ ((card τ + 2) * s)) ≤ G) : ∃ h ≠ 0, h ∈ N ∧ ∀ j, z j * h ∈ N := by
  classical
  have : aux_sym_7723 aux_sym_7787 aux_sym_7787 := aux_sym_5923 (fg_top_iff.2 inferInstance)
  have e0 : ∃ᶠ p in aux_sym_8188, p.Prime ∧ p ≡ 1 [MOD s] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one s0.ne').mono fun _ a => ⟨a.1, a⟩)
  have e1 : ∀ᶠ p in aux_sym_8188, (card τ + 2) * (s + 1) ≤ p := mem_inf_of_left (eventually_ge_atTop _)
  obtain ⟨p, ⟨pp, p1⟩, l, ⟨⟨o⟩, _, _⟩, aux_sym_1323, aux_sym_1492, aux_sym_4257, n1, aux_sym_6544, aux_sym_9620⟩ := (e0.and_eventually (e1.and ((aux_sym_6199 W red aux_sym_7787 S).1.and (((aux_sym_6815 W red S S).2 σ w Δ (aux_sym_53 f)).and
    (((aux_sym_6815 W red S S).2 _ _ Δ' (aux_sym_53 f')).and (Eventually.and aux_sym_1573 ((nz red q0).and ((nz red aux_sym_3129).and (eventually_ne_zero_of_submodule_finset_lem red fN (Finset.univ.image z)))))))))).exists
  have l' : s + 1 ≤ p := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans l
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' l').1 (Nat.ModEq.trans (Nat.add_mod_left s 1) p1.symm)
  replace hj : p = s * j + (s + 1) := by omega
  obtain ⟨D, r, -⟩ := aux_sym_1323
  obtain ⟨D', r', -⟩ := aux_sym_1492
  obtain ⟨C, c⟩ := AuxNs5267.aux_sym_2504.aux_sym_646 _ _ _ σ _ D pp r
  obtain ⟨C', c'⟩ := AuxNs5267.aux_sym_2504.aux_sym_646 _ _ _ _ _ D' pp r'
  have aux_sym_9003 : ∀ A : Set S, 1 ∈ aux_sym_2528 (W aux_sym_7787 p) (W S p) (span aux_sym_7787 (insert 1 A)) := fun A => by
    rw [← aux_eq_lem_8509 (W := W S p)]
    exact aux_sym_9404 (subset_span (mem_insert _ _))
  obtain ⟨a, a0, a1, a2⟩ := aux_sym_1814 C (aux_sym_4713 (W S p) ∘ Sum.elim t z) c'.gen c.lin ((c.mon fun _ => ⟨p - 1, Nat.sub_lt pp.pos one_pos⟩).trans (if_pos fun _ => Nat.sub_add_cancel pp.one_le))
    (aux_sym_9003 (range t)) (fun i => aux_sym_9404 (subset_span (.inr ⟨i, rfl⟩))) (aux_sym_9003 (range z)) (fun i => aux_sym_9404 (subset_span (.inr ⟨i, rfl⟩))) n1 aux_sym_6544 (aux_sym_9404 (mem_span_singleton_self q)) (aux_sym_9404 my)
    (((mul_le_mul' le_rfl ((mul_le_mul' (of_submodule_lem_8 _ _ _ _) (of_submodule_lem_8 _ _ _ _)).trans (le_of_submodule_lem_7 _ _ _ _))).trans (le_of_submodule_lem_7 _ _ _ _)).trans (aux_le_lem_2151 _ _ le)) hj l (aux_sym_4257 C c j _ (Finset.mem_singleton_self _) hj)
  obtain ⟨h, h1, h2, rfl⟩ := aux_sym_9620 a a0 (image_mono u a1) fun y m => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 m
    exact image_mono u (a2 i)
  exact ⟨h, fun e => a0 (e ▸ aux_lem_12473), h1, fun j => h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

theorem aux_sym_3140 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9394 : aux_sym_9017.cardDef_144) (lim : aux_sym_9017.AuxNs5132) (hres : aux_sym_9017.AuxNs3175) : auxDef_12227 := by
  intro L S σ ι τ _ _ _ _ _ _ _ _ O φ i u E w t z s G η q y aux_sym_6786 lo cs f aux_sym_3308 un hw aux_sym_490 s0 aux_sym_6904 aux_sym_5207 q0 aux_sym_3129 hη hG
  classical
  obtain ⟨W, red⟩ := AuxNs5267.aux_sym_9203.aux_lem_87 (k := aux_sym_7787)
  obtain ⟨d, aux_sym_8300, -, -, -, k⟩ := aux_sym_1466 aux_sym_7787 L f.fg σ O u i aux_sym_3308
  obtain ⟨aux_sym_5059, aux_sym_2567⟩ := k S φ w aux_sym_6786 lo cs hw
  have := aux_sym_5923 f.fg
  have := aux_sym_5923 aux_sym_5059
  obtain ⟨Δ, f₁, -⟩ := (aux_sym_7649 aux_sym_7787 S aux_sym_5059 _ w aux_sym_2567).1
  obtain ⟨Δ', f₂, -⟩ := (aux_sym_7649 aux_sym_7787 S aux_sym_5059 _ _ aux_sym_490).1
  obtain ⟨M, aux_sym_6060, aux_sym_1573, -, l⟩ := lim W red L σ u s (s + 1) _ _ s0 aux_sym_6904 (fg_span_singleton η) E f
  have h_step_53953 : ∀ m ∈ M, u i * m ∈ O := fun m q => aux_sym_308 aux_sym_9394 f d aux_sym_3308 un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) s0.ne', fun g a => aux_sym_7083.2 ((O.valuation_le_one_iff g).2 (aux_sym_5207 g a))⟩) m q)
  obtain ⟨N, fN, hN⟩ := aux_sym_4418 cs aux_sym_6060 h_step_53953
  have aux_sym_8178 := hres W red L σ u s (s + 1) _ _ s0 aux_sym_6904 (fg_span_singleton η) S O i φ w M aux_sym_3308 un aux_sym_6786 lo cs hw aux_sym_6060 aux_sym_5207 (fun b q => by
    obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 p
    rw [mul_add, mul_smul_comm, Algebra.smul_def]
    exact add_mem (mul_mem (d.2 c) hη.1) (h_step_53953 a' p')) aux_sym_1573
  obtain ⟨h, h0, h1, h2⟩ := ne_zero_of_derivation_submodule_lem red f₁ f₂ s0 fN (U := aux_decl_375 φ ((u i * ·) '' M)) (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, h_step_53953 m q, (congrArg φ (Subtype.ext e)).trans e'⟩) aux_sym_8178 q0 aux_sym_3129
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩) (mul_le.2 fun a p x m => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 p
      obtain ⟨g, b, e⟩ := hG x m
      rw [smul_mul_assoc]
      exact smul_mem _ c (subset_span ⟨⟨g, e.1⟩, b, e.2⟩))
  refine ⟨h, h0, fun p mp => ?_⟩
  obtain ⟨m, a, e⟩ := (hN (h * p)).1 (by
    rcases mp with rfl | ⟨j, rfl⟩
    · rwa [mul_one]
    · rw [mul_comm]
      exact h2 j)
  exact ⟨m, e, fun U aux_sym_1596 n β h_step_31829 x y => l U aux_sym_1596 n β h_step_31829 (.inr ⟨x, aux_sym_4680 y aux_sym_1596.2⟩) m a⟩

theorem aux_sym_7063 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9394 : aux_sym_9017.cardDef_144) (rel : aux_sym_9017.auxDef_3761) (aux_sym_7975 : aux_sym_9017.submoduleDef_7) (lim : aux_sym_9017.AuxNs5132) (hres : aux_sym_9017.AuxNs3175) (aux_sym_10921 : AuxNs2186.C.auxDef_8799) : AuxNs2186.C.AuxNs3713 := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε v Δ aux_sym_6786 lo cs f aux_sym_3308 un aux_sym_6589 f' μ z g c a w m m0 aux_sym_3939 aux_sym_3731 μ1 aux_sym_490 aux_sym_6713 c0 hw hc
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 k).injective
  have e : ∀ x b, b ∈ AuxNs2186.C.aux_sym_4713 φ (u i) E μ x ↔ aux_sym_2464 φ (u i) E μ x b := fun x b =>
    ⟨fun ⟨a, ⟨g, p, q⟩, r⟩ => ⟨g, (((aux_sym_10921 k L f.fg σ u E f).1 μ x).1 g).1 p, (show u i ^ x * g = a from q).symm ▸ a.2, (congrArg φ (Subtype.ext q)).trans r⟩,
      fun ⟨g, p, q⟩ => ⟨⟨_, q.1⟩, ⟨g, (((aux_sym_10921 k L f.fg σ u E f).1 μ x).1 g).2 p, rfl⟩, q.2⟩⟩
  simp only [e] at hw hc ⊢
  exact card_ne_zero_of_derivation_alg_hom_lem aux_sym_7649 rel aux_sym_7975 (aux_sym_3140 aux_sym_7649 aux_sym_1466 aux_sym_9394 lim hres) ε aux_sym_6786 lo cs f un aux_sym_6589 f'.tb m0 aux_sym_3939 aux_sym_3731 μ1 aux_sym_490 aux_sym_6713 c0 hw hc
end AuxNs2186.AuxNs2507.C
