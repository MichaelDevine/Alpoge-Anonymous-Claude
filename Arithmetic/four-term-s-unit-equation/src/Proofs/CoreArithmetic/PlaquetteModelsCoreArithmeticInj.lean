module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs1872

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma core_arithmetic_prop_of_inj_lem_34 {J N T V : Type} (nm : J → Option N) (mvpoly_poly_le_of_submodule_lem : J → Prop) (cd : N → T) (hcd : cd.Injective)
    {ac : J → Prop} {convexMeasureDef_652 : J → F} {tg : J → T} {polynomial_rings_eq_lem_1228 : J → V} (val : N → V)
    (hac : ∀ i, ac i ↔ nm i ≠ none) (hro : ∀ i n, nm i = some n → convexMeasureDef_652 i = propIndicator (mvpoly_poly_le_of_submodule_lem i))
    (core_arithmetic_eq_lem_3266 : ∀ i n, nm i = some n → tg i = cd n)
    (huniq : ∀ i k n, nm i = some n → nm k = some n → (mvpoly_poly_le_of_submodule_lem i ↔ mvpoly_poly_le_of_submodule_lem k) → i = k)
    (hex : ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (mvpoly_poly_le_of_submodule_lem k ↔ ¬ mvpoly_poly_le_of_submodule_lem i))
    (zmodDef_48 : ∀ i n, nm i = some n → ¬ mvpoly_poly_le_of_submodule_lem i → polynomial_rings_eq_lem_1228 i = val n) :
    IsCombinatoricsGraphExistsPred22 ac convexMeasureDef_652 tg polynomial_rings_eq_lem_1228 ↔ ∀ i n, nm i = some n → mvpoly_poly_le_of_submodule_lem i → polynomial_rings_eq_lem_1228 i = val n := by
  have statement_type_bridge : ∀ i k n, nm i = some n → ac k → tg i = tg k → nm k = some n := fun i k n hi hk e => by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
    rw [core_arithmetic_eq_lem_3266 i n hi, core_arithmetic_eq_lem_3266 k m hm] at e
    rw [hm, hcd e]
  have act : ∀ i n, nm i = some n → ac i := fun i n hi => (hac i).2 (by simp [hi])
  constructor
  · intro h i n hi li
    obtain ⟨j, derivMvpolyPolyDef_2, e, r, v, -⟩ := h i (act i n hi)
    have hj := statement_type_bridge i j n hi derivMvpolyPolyDef_2 e
    rw [hro i n hi, hro j n hj] at r
    exact v.trans (zmodDef_48 j n hj fun matrix_det_prod_eq_lem_42 => r (core_arithmetic_eq_lem_7614 (iff_of_true li matrix_det_prod_eq_lem_42)))
  · intro h i polynomial_rings_eq_lem_3548
    have all : ∀ k n, nm k = some n → polynomial_rings_eq_lem_1228 k = val n := fun k n hk => by
      by_cases abs_exists_lem_148 : mvpoly_poly_le_of_submodule_lem k
      exacts [h k n hk abs_exists_lem_148, zmodDef_48 k n hk abs_exists_lem_148]
    obtain ⟨n, hi⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 polynomial_rings_eq_lem_3548)
    obtain ⟨j, hj, matrix_det_prod_eq_lem_42⟩ := hex i n hi
    refine ⟨j, act j n hj, by rw [core_arithmetic_eq_lem_3266 i n hi, core_arithmetic_eq_lem_3266 j n hj], ?_, by rw [all i n hi, all j n hj], fun k abelian_heights_le_lem_112 e => ?_⟩
    · rw [hro i n hi, hro j n hj]
      by_cases li : mvpoly_poly_le_of_submodule_lem i <;> simp [matrix_det_prod_eq_lem_42, li]
    · have hk := statement_type_bridge i k n hi abelian_heights_le_lem_112 e
      by_cases abs_exists_lem_148 : mvpoly_poly_le_of_submodule_lem k ↔ mvpoly_poly_le_of_submodule_lem i
      · exact .inl (huniq k i n hk hi abs_exists_lem_148)
      · exact .inr (huniq k j n hk hj (by tauto))

lemma core_arithmetic_eq_of_inj_lem_48 {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    IsSumEqZeroPred6 (fun _ => 1) ν v (ν j) = v j := by
  simp only [IsSumEqZeroPred6, true_and, hν.eq_iff, sum_exists_lem_338]

lemma CoreArithmeticNs1872.inj_iff_lem_28 (𝓛 : CoreArithmeticNs1872) : 𝓛.tensorLiouvilleDef_16.Injective := fun n m h =>
  Prod.ext (funext fun t => congrFun h (.inl t)) (𝓛.cn.injective (funext fun t => congrFun h (.inr t)))

namespace WittSubspaceNs422
variable {𝓛 : CoreArithmeticNs1872} {p : WittSubspaceNs422 𝓛}

lemma core_arithmetic_iff_lem_944 (hp : p.ConvexMeasureSitesNs2) {n : 𝓛.MatrixLinearNs1586} {c : Fin (𝓛.H + 1)} :
    p.IsCoreArithmeticExistsPred54 n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold IsCoreArithmeticExistsPred54
  constructor
  · intro h
    split_ifs at h with hn
    obtain rfl := Option.some.inj h
    exact ⟨_, _, _, hn.choose_spec⟩
  · rintro ⟨g, k, s, h⟩
    have hn : ∃ s : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906, p.src s.1 s.2 = some n := ⟨((g, c, k), s), h⟩
    rw [dite_eq_left hn, (hp.1 n _ _ _ _ hn.choose_spec h).1]

lemma core_arithmetic_iff_lem_330 (hp : p.ConvexMeasureSitesNs2) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170) (c : Fin (𝓛.H + 1)) :
    matrixDef_726 (p.sum_eq_lem_20 o) = c ↔ p.IsCoreArithmeticExistsPred54 (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [sum_eq_lem_20, hd, Option.elim_some, abs_le_lem_134 (d.2.trans_le hb), Option.some_inj, Fin.val_inj]

structure CoreArithmeticNs444 (p : WittSubspaceNs422 𝓛) : Prop where
  inj : (𝓛.ψ p.sum_eq_lem_20).Injective
  cell : ∀ o g q, 𝓛.ψ p.sum_eq_lem_20 o = (g, .inl q) → p.IsCoreArithmeticExistsPred54 (o.1, .inl o.2) = some q.1

lemma core_arithmetic_eq_lem_18000 (hp : p.ConvexMeasureSitesNs2) (hψ : 𝓛.IsInjAbsLePred4) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.CoreArithmeticNs444 := by
  obtain ⟨h1, h2⟩ := hψ p.sum_eq_lem_20 (fun c => by simpa only [core_arithmetic_iff_lem_330 hp hb] using hp.2.2.2.2 c) fun o => by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
    rw [(core_arithmetic_iff_lem_330 hp hb o d).2 hd]
    exact d.2
  exact ⟨h1, fun o g q h => (core_arithmetic_iff_lem_330 hp hb o q.1).1 (h2 o g q h)⟩

variable {c : Fin (𝓛.H + 1)} {g : BitHypercube 𝓛.T} {n : 𝓛.MatrixLinearNs1586}

lemma core_arithmetic_iff_lem_310 {s : 𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906} : p.coreArithmeticDef_64 c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma core_arithmetic_iff_lem_912 (hψ : p.CoreArithmeticNs444) {q : Fin 𝓛.π} : p.coreArithmeticDef_64 c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.sum_eq_lem_20 o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [coreArithmeticDef_64, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec, Option.some.inj e⟩, fun ⟨o, ho, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, _⟩ => h ⟨o, ho⟩

lemma core_arithmetic_iff_lem_122 (hψ : p.CoreArithmeticNs444) {r : Fin 𝓛.CombinatoricsGraphNs470} : p.coreArithmeticDef_64 c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.sum_eq_lem_20 o = (g, .inr r) ∧ p.IsCoreArithmeticExistsPred54 (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [coreArithmeticDef_64, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec.1, h.choose_spec.2, Option.some.inj e⟩, fun ⟨o, ho, _, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.1.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, hc, _⟩ => h ⟨o, ho, hc⟩

lemma core_arithmetic_iff_lem_570 {u : Fin 𝓛.ArtinGaloisNs2632 × Bool ⊕ Fin 𝓛.matrix_linear_prop_lem_860} : p.coreArithmeticDef_64 c g (.inr (.inr (.inr u))) = some n ↔
    p.IsCoreArithmeticExistsPred54 (g, .inr u) = some c ∧ (g, .inr u) = n := by
  simp only [coreArithmeticDef_64, Sum.elim_inr]
  split_ifs with h <;> simp [h]

def coreArithmeticDef_1678 (p : WittSubspaceNs422 𝓛) (n : 𝓛.MatrixLinearNs1586) : BitHypercube 𝓛.T × 𝓛.MatrixLinearNs2282 :=
  n.2.elim (fun q => ((𝓛.ψ p.sum_eq_lem_20 (n.1, q)).1, .inr ((𝓛.ψ p.sum_eq_lem_20 (n.1, q)).2.map Prod.snd .inl)))
    fun u => (n.1, .inr (.inr (.inr u)))

lemma abs_eq_lem_410 : ¬ (p.coreArithmeticDef_1678 n).2.isLeft := by
  obtain ⟨g, q | u⟩ := n <;> simp [coreArithmeticDef_1678]

lemma core_arithmetic_iff_lem_716 (hψ : p.CoreArithmeticNs444) {i : BitHypercube 𝓛.T × 𝓛.MatrixLinearNs2282} (hi : ¬ i.2.isLeft) :
    p.coreArithmeticDef_64 c i.1 i.2 = some n ↔ i = p.coreArithmeticDef_1678 n ∧ p.IsCoreArithmeticExistsPred54 n = some c := by
  constructor
  · obtain ⟨g, s | q | r | u⟩ := i
    · simp at hi
    · intro h
      obtain ⟨o, ho, rfl⟩ := (core_arithmetic_iff_lem_912 hψ).1 h
      exact ⟨by simp [coreArithmeticDef_1678, ho], hψ.cell o g _ ho⟩
    · intro h
      obtain ⟨o, ho, hc, rfl⟩ := (core_arithmetic_iff_lem_122 hψ).1 h
      exact ⟨by simp [coreArithmeticDef_1678, ho], hc⟩
    · intro h
      obtain ⟨hc, rfl⟩ := core_arithmetic_iff_lem_570.1 h
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, q | u⟩ := n
    · rcases ho : 𝓛.ψ p.sum_eq_lem_20 (g, q) with ⟨g', ⟨d, q'⟩ | r⟩ <;> simp only [coreArithmeticDef_1678, Sum.elim_inl, ho]
      · obtain rfl : d = c := Option.some.inj ((hψ.cell _ _ _ ho).symm.trans hc)
        exact (core_arithmetic_iff_lem_912 hψ).2 ⟨_, ho, rfl⟩
      · exact (core_arithmetic_iff_lem_122 hψ).2 ⟨_, ho, hc, rfl⟩
    · exact core_arithmetic_iff_lem_570.2 ⟨hc, rfl⟩

lemma core_arithmetic_eq_lem_23756 (hp : p.ConvexMeasureSitesNs2) (hψ : p.CoreArithmeticNs444) (i k : BitHypercube 𝓛.T × 𝓛.MatrixLinearNs2282) (hi : p.coreArithmeticDef_64 c i.1 i.2 = some n)
    (hk : p.coreArithmeticDef_64 c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    obtain ⟨g', s' | u⟩ := k
    swap; · simp at e
    obtain ⟨e1, e2⟩ := hp.1 n _ _ _ _ hi hk
    simp only [Prod.mk.injEq, true_and] at e1
    exact Prod.ext e1.1 (congrArg Sum.inl (Prod.ext e1.2 e2))
  · exact ((core_arithmetic_iff_lem_716 hψ li).1 hi).1.trans ((core_arithmetic_iff_lem_716 hψ (mt e.2 li)).1 hk).1.symm

lemma core_arithmetic_iff_lem_536 (hp : p.ConvexMeasureSitesNs2) (hψ : p.CoreArithmeticNs444) (i : BitHypercube 𝓛.T × 𝓛.MatrixLinearNs2282) (hi : p.coreArithmeticDef_64 c i.1 i.2 = some n) :
    ∃ k : BitHypercube 𝓛.T × 𝓛.MatrixLinearNs2282, p.coreArithmeticDef_64 c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    refine ⟨p.coreArithmeticDef_1678 n, (core_arithmetic_iff_lem_716 hψ abs_eq_lem_410).2 ⟨rfl, (core_arithmetic_iff_lem_944 hp).2 ⟨_, _, _, hi⟩⟩, ?_⟩
    exact iff_of_false abs_eq_lem_410 (not_not.2 li)
  · obtain ⟨g, k, s, h⟩ := (core_arithmetic_iff_lem_944 hp).1 ((core_arithmetic_iff_lem_716 hψ li).1 hi).2
    exact ⟨(g, .inl (k, s)), h, iff_of_true rfl li⟩
end WittSubspaceNs422

end
end PlacedTensorLiouville.PlaquetteModels
