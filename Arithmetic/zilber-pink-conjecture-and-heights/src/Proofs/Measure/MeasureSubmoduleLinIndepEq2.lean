module

public import Proofs.Measure.MeasureSubmoduleZmod8

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (finsetDef_426 card_eq_lem_80 aux_lem_12682 aux_sym_10659 aux_lem_1273 eq_of_finset_lem_23)
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (iff_of_finset_lem_31 aux_lem_22646 aux_lem_3397 aux_sym_9113 of_finset_card_lem_16 aux_sym_10511)
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (aux_eq_lem_8772)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Indep
export _root_.aux_sym_4249.aux_sym_1256.Indep (aux_decl_574)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Indep
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Loc
export _root_.aux_sym_4249.aux_sym_1256.Loc (aux_sym_352)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Loc
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2909 (aux_decl_574)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_2528 zmod_eq_lem_14 of_finset_lem_335 of_lin_indep_zmod_lem_4 aux_lem_14401 aux_iff_lem_1763)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1557
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

private theorem eq_of_zmod_lem_220 (x : ZMod (p ^ (j + 1))) :
    aux_sym_1611 p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  show ((x.val / p ^ 0 : ℕ) : ZMod p) = _
  rw [pow_zero, Nat.div_one, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem eq_of_zmod_lem_123 (c : ZMod (p ^ (j + 1))) (a : aux_sym_7019 p j) :
    zmodDef_53 (c • a) = aux_sym_1611 p 0 c • zmodDef_53 a :=
  Finsupp.ext fun _ => aux_sym_2518 _ _

theorem aux_sym_2305 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem aux_eq_lem_8300 (a b : aux_sym_7019 p j) : zmodDef_53 (a + b) = zmodDef_53 a + zmodDef_53 b :=
  Finsupp.ext fun _ => aux_sym_1907 _ _

theorem eq_of_zmod_lem_286 (s : ZMod p) (a : aux_sym_7019 p j) :
    zmodDef_53 ((s.val : ZMod (p ^ (j + 1))) • a) = s • zmodDef_53 a := by
  rw [eq_of_zmod_lem_123, eq_of_zmod_lem_220, map_natCast, ZMod.natCast_zmod_val]

theorem finsupp_eq_lem_118 (i : ℕ) : zmodDef_53 (aux_sym_253 i : aux_sym_7019 p j) = Finsupp.single i 1 := by
  ext m; simp [zmodDef_53, aux_sym_253, Finsupp.single_apply, eq_of_zmod_lem_220]

private theorem linear_map_zmod_eq_lem_3 (g : aux_sym_2902 p j) (l : ℕ) :
    ((zmod_eq_lem_14 (p := p) (n := j)).choose g : (ℕ →₀ ZMod p) ≃ₗ[ZMod p] (ℕ →₀ ZMod p))
      (Finsupp.single l 1) = zmodDef_53 (aux_sym_53 g l) := by
  rw [← finsupp_eq_lem_118]; exact (zmod_eq_lem_14 (p := p) (n := j)).choose_spec.2.1 g _

private theorem aux_ne_zero_lem_778 (g : aux_sym_2902 p j) (l : ℕ) : zmodDef_53 (aux_sym_53 g l) ≠ 0 := by
  rw [← linear_map_zmod_eq_lem_3]
  exact fun e => Finsupp.single_ne_zero.2 one_ne_zero
    (((zmod_eq_lem_14 (p := p) (n := j)).choose g).1.map_eq_zero_iff.1 e)

theorem aux_lem_21082 (g : aux_sym_2902 p j) : LinearIndependent (ZMod p) ![zmodDef_53 (aux_sym_53 g 0), zmodDef_53 (aux_sym_53 g 1)] := by
  have hs : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : ℕ →₀ ZMod p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => by
      simpa using And.intro (congrArg (· 0) e) (congrArg (· 1) e)
  convert hs.map' ((zmod_eq_lem_14 (p := p) (n := j)).choose g).1.toLinearMap
    ((zmod_eq_lem_14 (p := p) (n := j)).choose g).1.ker using 1
  ext1 i; fin_cases i <;> exact (linear_map_zmod_eq_lem_3 g _).symm

def zmod_aux : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty

theorem ne_of_zmod_lem_13 (s : OnePoint (ZMod p)) : s ≠ zmod_aux s := by
  induction s using OnePoint.rec <;> simp [zmod_aux]

theorem lin_indep_zmod_lem_4 {d d' : auxDef_270 p} (h : LinearIndependent (ZMod p) ![d, d'])
    (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![zmodDef_303 p d d' s, zmodDef_303 p d d' (zmod_aux s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [zmodDef_303, zmod_aux] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h

theorem aux_ne_zero_lem_46 {d d' : auxDef_270 p} (h : LinearIndependent (ZMod p) ![d, d'])
    (s : OnePoint (ZMod p)) :
    zmodDef_303 p d d' s ≠ 0 :=
  (lin_indep_zmod_lem_4 h s).ne_zero 0

structure AuxNs3029 (g g' : aux_sym_2902 p j) (s : OnePoint (ZMod p)) : Prop where
  line : aux_sym_9634 (aux_sym_53 g' 0) = aux_sym_4010 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) s
  fld_680 : aux_sym_9634 (aux_sym_53 g' 1) = aux_sym_8286 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) s
  fld_2594 : zmodDef_53 (aux_sym_53 g' 0) = zmodDef_303 p (zmodDef_53 (aux_sym_53 g 0)) (zmodDef_53 (aux_sym_53 g 1)) s
  fld_2517 : zmodDef_53 (aux_sym_53 g' 1) = zmodDef_303 p (zmodDef_53 (aux_sym_53 g 0)) (zmodDef_53 (aux_sym_53 g 1)) (zmod_aux s)
  span : Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' ({0, 1} : Finset ℕ))

theorem aux_lem_7841 (g : aux_sym_2902 p j) (s : OnePoint (ZMod p)) : ∃ g', AuxNs3029 g g' s := by
  have h := aux_lem_21082 g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', hg⟩ := aux_lem_30523 ![aux_sym_53 g 1, aux_sym_53 g 0]
      (by convert LinearIndependent.pair_symm_iff.1 h using 1; ext1 i; fin_cases i <;> rfl)
      Fin.valEmbedding
    have e₀ : aux_sym_53 g' 0 = aux_sym_53 g 1 := hg 0
    have e₁ : aux_sym_53 g' 1 = aux_sym_53 g 0 := hg 1
    refine ⟨g', congrArg aux_sym_9634 e₀, congrArg aux_sym_9634 e₁, congrArg zmodDef_53 e₀, by simp [e₁, zmodDef_303, zmod_aux], ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      e₀, e₁, Set.pair_comm]
  | coe s =>
    have aux_sym_2528 : zmodDef_53 (aux_sym_53 g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • aux_sym_53 g 1) =
        zmodDef_53 (aux_sym_53 g 0) + s • zmodDef_53 (aux_sym_53 g 1) := by
      rw [aux_eq_lem_8300, eq_of_zmod_lem_286]
    obtain ⟨g', hg⟩ := aux_lem_30523 ![aux_sym_53 g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • aux_sym_53 g 1, aux_sym_53 g 1]
      (by
        convert (LinearIndependent.pair_add_smul_left_iff s).2 h using 1
        ext1 i; fin_cases i
        · exact aux_sym_2528
        · rfl)
      Fin.valEmbedding
    have e₀ : aux_sym_53 g' 0 = aux_sym_53 g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • aux_sym_53 g 1 := hg 0
    have e₁ : aux_sym_53 g' 1 = aux_sym_53 g 1 := hg 1
    refine ⟨g', ?_, congrArg aux_sym_9634 e₁, (congrArg zmodDef_53 e₀).trans aux_sym_2528, congrArg zmodDef_53 e₁, ?_⟩
    · rw [e₀, aux_sym_9634, aux_lem_32335, aux_eq_lem_4425]
      rfl
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
        e₀, e₁]
      apply le_antisymm <;>
        rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
        simp only [SetLike.mem_coe, Submodule.mem_span_pair]
      · exact ⟨⟨1, _, by rw [one_smul]⟩, 0, 1, by simp⟩
      · exact ⟨⟨1, -((s.val : ℕ) : ZMod (p ^ (j + 1))), by simp⟩, 0, 1, by simp⟩

omit [Fact p.Prime] in
theorem aux_lem_32901 (i : ℕ) : aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) i) = aux_sym_271 (p ^ (j + 1)) (aux_sym_5913 i) :=
  finsupp_eq_lem_8 aux_sym_5913 i

theorem aux_lem_18254 (g : aux_sym_2902 p j) : AuxNs2909 (aux_sym_352 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1))) :=
  aux_sym_1069.aux_lem_17925 (of_lin_indep_zmod_lem_4 aux_sym_5913 ![aux_sym_53 g 0, aux_sym_53 g 1] (by
    convert aux_lem_21082 g using 1; ext1 i; fin_cases i <;> rfl))
    (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1)))

theorem aux_lem_12405 (g : aux_sym_2902 p j) (i : ℕ) : AuxNs2909 (aux_sym_9634 (aux_sym_53 g i)) :=
  (aux_iff_lem_1763.1 (of_lin_indep_zmod_lem_4 aux_sym_5913 (fun _ : Fin 1 => aux_sym_53 g i)
    (linearIndependent_unique_iff.2 (aux_ne_zero_lem_778 g i)))).1 0

theorem aux_lem_28708 {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    ∃ σ : auxDef_4947, aux_decl_574 σ E₁ = aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 0) ∧ aux_decl_574 σ E₂ = aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 1) :=
  aux_sym_1069.aux_lem_2523 hE.1 (aux_lem_18254 1).1
    (aux_sym_1069.aux_lem_22646 hE (aux_lem_18254 1))

private theorem finset_lem_53 (q l : ℕ) : DependsOn (aux_sym_271 q l) ({aux_sym_225 q l} : Finset aux_sym_247) :=
  fun ω ω' h => by simp only [aux_sym_271, h (aux_sym_225 q l) (by simp)]

theorem eq_of_zmod_lem_167 {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Indep (aux_sym_352 E₁ E₂) Z) :
    ∃ σ : auxDef_4947, aux_decl_574 σ E₁ = aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 0) ∧ aux_decl_574 σ E₂ = aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 1) ∧
      finsetDef_341 p j (aux_decl_574 σ Z) := by
  have hq := aux_sym_2305 p j
  obtain ⟨I₁, hI₁⟩ := aux_sym_5944.2.1
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (I₁.image Prod.snd)
  obtain ⟨k', hk'⟩ :=
    Infinite.exists_notMem_finset ((insert (aux_sym_225 (p ^ (j + 1) + 1) k) I₁).image Prod.snd)
  have hN : p ^ (j + 1) + 1 ≤ Fintype.card
      (aux_sym_1069.finsetDef_426 (insert (aux_sym_225 (p ^ (j + 1) + 1) k) I₁)) := by
    simp only [aux_sym_1069.finsetDef_426, Fintype.card_pi, Fintype.card_fin]
    rw [Finset.prod_coe_sort _ AuxClass.size]
    refine le_trans ?_ (Nat.le_of_dvd (Finset.prod_pos fun a _ => by change 0 < a.1 + 2; omega)
      (Finset.dvd_prod_of_mem _ (Finset.mem_insert_self _ _)))
    change _ ≤ p ^ (j + 1) + 1 - 2 + 2; omega
  set J := insert (aux_sym_225 (p ^ (j + 1) + 1) k) I₁ with aux_sym_5952
  set N := Fintype.card (aux_sym_1069.finsetDef_426 J) with h_step_11421
  have hn : aux_sym_225 N k' ∉ J := fun h => hk' (Finset.mem_image_of_mem Prod.snd h)
  have hcard : Fintype.card (aux_sym_1069.finsetDef_426 {aux_sym_225 N k'}) = N :=
    aux_sym_1069.card_eq_lem_80 (by omega) k'
  let e := Fintype.equivOfCardEq hcard
  have h_step_2765 : (aux_sym_788.aux_decl_51 {aux_sym_225 N k'}).Is fun ω => e (aux_sym_9859 {aux_sym_225 N k'} ω) :=
    aux_sym_1069.iff_of_finset_lem_31.2 (by rw [← eq_of_finset_lem_348 {aux_sym_225 N k'}]; ext ω ω'; exact e.injective.eq_iff)
  have h_step_45997 : AuxNs2909 fun ω => e (aux_sym_9859 {aux_sym_225 N k'} ω) := aux_sym_1069.of_finset_card_lem_16 h_step_2765 hcard
  obtain ⟨g, h_step_5591, -⟩ := aux_sym_1069.eq_of_finset_lem_23 (Finset.disjoint_singleton_left.2 hn)
    h_step_2765 (aux_sym_1069.iff_of_finset_lem_31.2 (eq_of_finset_lem_348 J)) h_step_45997 (of_finset_lem_335 J)
  have h_step_25692 : DependsOn (aux_decl_574 g Z) ↑({aux_sym_225 N k'} : Finset aux_sym_247) := by
    refine aux_sym_1069.aux_lem_12682 (aux_sym_1069.aux_sym_10659 h_step_2765) ?_
    rw [← h_step_5591]
    have hJ' : DependsOn Z (J : Set aux_sym_247) :=
      hI₁.mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
    have hf : auxDef_10189 Z (aux_sym_9859 J) := fun ω ω' e => hJ' (by
      have e' : (Setoid.ker (aux_sym_9859 J)) ω ω' := e
      rw [eq_of_finset_lem_348] at e'; exact fun n hn => congrFun e' ⟨n, hn⟩)
    exact fun ω ω' e => hf _ _ e
  have h_step_32633 : ∀ l, DependsOn (aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) l)) ↑({aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 l)} : Finset aux_sym_247) :=
    fun l => by rw [aux_lem_32901]; exact finset_lem_53 _ _
  have hsize : N - 2 ≠ p ^ (j + 1) - 2 := by omega
  have h_step_37116 : Indep (aux_sym_352 (aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 0)) (aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 1))) (aux_decl_574 g Z) := by
    refine of_finset_lem_76 (aux_sym_1069.aux_lem_1273 (h_step_32633 0) (h_step_32633 1)) h_step_25692
      (Finset.disjoint_singleton_right.2 fun h => ?_)
    rcases Finset.mem_union.1 h with h | h <;>
      exact hsize (congrArg Prod.fst (Finset.mem_singleton.1 h))
  have hU := aux_lem_18254 (1 : aux_sym_2902 p j)
  obtain ⟨h, h_step_10390, h_step_53240⟩ := aux_sym_1069.aux_lem_2523 (Loc.aux_sym_352 (AuxNs2909.aux_decl_574 hE g).1 ⟨_, h_step_25692⟩)
      (Loc.aux_sym_352 hU.1 ⟨_, h_step_25692⟩)
    (aux_sym_1069.aux_lem_3397 (Indep.aux_decl_574 aux_sym_5944 g) h_step_37116
        (aux_sym_1069.aux_lem_22646 (AuxNs2909.aux_decl_574 hE g) hU) fun _ => rfl)
  refine ⟨h * g, ?_, ?_, ⟨{aux_sym_225 N k'}, ?_, fun l hl => ?_⟩⟩
  · rw [aux_sym_1069.aux_eq_lem_8772]; exact congrArg (fun F ω => (F ω).1) h_step_10390
  · rw [aux_sym_1069.aux_eq_lem_8772]; exact congrArg (fun F ω => (F ω).2) h_step_10390
  · rw [aux_sym_1069.aux_eq_lem_8772, h_step_53240]; exact h_step_25692
  · exact hsize (congrArg Prod.fst (Finset.mem_singleton.1 hl)).symm

theorem aux_eq_lem_9803 (σ : auxDef_4947) (x : W.M.F) : aux_sym_2804 (σ • x) = aux_sym_2804 x :=
  (congrArg (dist _) (aux_sym_9332 σ).symm).trans (dist_smul σ x 0)

theorem eq_of_zmod_lem_278 {q y : aux_sym_6687 W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (σ : auxDef_4947) (s) : σ • aux_sym_5829 q y E₁ E₂ s = aux_sym_5829 q y (aux_decl_574 σ E₁)
        (aux_decl_574 σ E₂) s := by
  have hl := aux_lem_14401 hE s
  rw [aux_sym_5829, aux_sym_5829, aux_sym_5795, hq σ _ (aux_sym_1069.aux_sym_9113 hl.1),
    hy σ _ (aux_sym_1069.aux_sym_10511 hl.1)]
  induction s using OnePoint.rec <;> rfl

variable [W.IsDense]

theorem aux_lem_28234 {x : aux_sym_6687 W (j + 1)} (hx : Eqv x) (g : aux_sym_2902 p j) : (auxDef_9214 aux_sym_5913 g 0).aux_sym_10349 W
    (x (aux_sym_9634 (aux_sym_53 g 1))) := by
  have hq := aux_sym_2305 p j
  have aux_sym_6589 : aux_decl_574 (aux_sym_7793 (p ^ (j + 1)) aux_sym_5913 g)⁻¹ (aux_sym_9634 (aux_sym_53 g 1)) = aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 1) := by
    rw [← map_inv, aux_sym_9634, eq_of_zmod_lem_98 aux_sym_5913 hq]
    congr 1
    show (g⁻¹ * g).1 (aux_sym_253 1) = aux_sym_253 1
    rw [inv_mul_cancel]
    rfl
  change AuxNs1285 W {aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 0)} ((aux_sym_7793 (p ^ (j + 1)) aux_sym_5913 g)⁻¹ • x (aux_sym_9634 (aux_sym_53 g 1)))
  rw [hx _ _ (aux_lem_12405 g 1), aux_sym_6589]
  have hl : AuxNs6681 {aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 1)} (x (aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 1))) :=
    aux_sym_34.aux_sym_7447 (Eqv.aux_sym_35 hx (aux_lem_12405 1 1))
      (by rw [aux_lem_32901]; exact finset_lem_53 _ _)
  refine AuxNs6681.aux_sym_90 hl (Finset.disjoint_singleton.2 fun h => ?_)
  exact absurd (congrArg Prod.snd h) (by change 2 * 0 ≠ 2 * 1; omega)

theorem AuxNs4587.aux_sym_90 {y : W.M.F} (hy : AuxNs4587 p j y) (i : ℕ) : (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_10349 W y := by
  obtain ⟨I, hI, hA⟩ := hy
  change AuxNs1285 W {aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 i)} ((aux_sym_7793 (p ^ (j + 1)) aux_sym_5913 1)⁻¹ • y)
  rw [map_one, inv_one, one_smul]
  exact AuxNs6681.aux_sym_90 hI (Finset.disjoint_singleton_left.2 (hA _))

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1557
