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
  have h_step_hyp_59938 : ∀ i k n m, nm i = some n → nm k = some m → (tg i = tg k ↔ n = m) := fun i k n m hi hk => by
    rw [core_arithmetic_eq_lem_3266 i n hi, core_arithmetic_eq_lem_3266 k m hk, hcd.eq_iff]
  constructor
  · intro h i n hi hl
    obtain ⟨j, hj, ht, hr, core_arithmetic_eq_lem_15176, -⟩ := h i ((hac i).2 (by simp [hi]))
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac j).1 hj)
    obtain rfl := (h_step_hyp_59938 i j n m hi hm).1 ht
    rw [core_arithmetic_eq_lem_15176, zmodDef_48 j n hm]
    intro hlj
    exact hr (by rw [hro i n hi, hro j n hm, core_arithmetic_eq_zero_lem_194 hl, core_arithmetic_eq_zero_lem_194 hlj])
  · intro h i hi
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 hi)
    have core_arithmetic_eq_lem_15176 : ∀ k, nm k = some n → polynomial_rings_eq_lem_1228 k = val n := fun k hk => by
      by_cases hl : mvpoly_poly_le_of_submodule_lem k
      · exact h k n hk hl
      · exact zmodDef_48 k n hk hl
    obtain ⟨j, hj, hlj⟩ := hex i n hn
    refine ⟨j, (hac j).2 (by simp [hj]), (h_step_hyp_59938 i j n n hn hj).2 rfl, ?_, by rw [core_arithmetic_eq_lem_15176 i hn, core_arithmetic_eq_lem_15176 j hj], ?_⟩
    · rw [hro i n hn, hro j n hj]
      by_cases hl : mvpoly_poly_le_of_submodule_lem i
      · rw [core_arithmetic_eq_zero_lem_194 hl, core_arithmetic_eq_zero_lem_742 (fun h' => hlj.1 h' hl)]; exact one_ne_zero
      · rw [core_arithmetic_eq_zero_lem_742 hl, core_arithmetic_eq_zero_lem_194 (hlj.2 hl)]; exact zero_ne_one
    · intro k hk ht
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
      obtain rfl := (h_step_hyp_59938 i k n m hn hm).1 ht
      by_cases e : mvpoly_poly_le_of_submodule_lem k ↔ mvpoly_poly_le_of_submodule_lem i
      · exact .inl (huniq k i n hm hn e)
      · exact .inr (huniq k j n hm hj (by tauto))

lemma core_arithmetic_eq_of_inj_lem_48 {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    IsSumEqZeroPred6 (fun _ => 1) ν v (ν j) = v j := by
  simp [IsSumEqZeroPred6, hν.eq_iff, sum_exists_lem_338]

lemma CoreArithmeticNs1872.inj_iff_lem_28 (𝓛 : CoreArithmeticNs1872) : 𝓛.tensorLiouvilleDef_16.Injective := by
  intro n m h
  have h1 : n.1 = m.1 := funext fun t => congrFun h (.inl t)
  have h2 : 𝓛.cn n.2 = 𝓛.cn m.2 := funext fun t => congrFun h (.inr t)
  exact Prod.ext h1 (𝓛.cn.injective h2)

namespace WittSubspaceNs422
variable {𝓛 : CoreArithmeticNs1872} {p : WittSubspaceNs422 𝓛}

lemma core_arithmetic_iff_lem_944 (hp : p.ConvexMeasureSitesNs2) {n : 𝓛.MatrixLinearNs1586} {c : Fin (𝓛.H + 1)} :
    p.IsCoreArithmeticExistsPred54 n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold IsCoreArithmeticExistsPred54
  constructor
  · split_ifs with h
    · intro e
      obtain rfl := Option.some_inj.1 e
      exact ⟨_, _, _, h.choose_spec⟩
    · simp
  · rintro ⟨g, k, s, hs⟩
    have h : ∃ s : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906, p.src s.1 s.2 = some n := ⟨((g, c, k), s), hs⟩
    simp only [h, ↓reduceDIte, (hp.1 n _ _ _ _ h.choose_spec hs).1]

lemma core_arithmetic_iff_lem_330 (hp : p.ConvexMeasureSitesNs2) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170) (c : Fin (𝓛.H + 1)) :
    matrixDef_726 (p.sum_eq_lem_20 o) = c ↔ p.IsCoreArithmeticExistsPred54 (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  simp only [sum_eq_lem_20, hd, Option.elim]
  rw [abs_le_lem_134 (lt_of_lt_of_le d.2 hb), Fin.val_inj, Option.some_inj]

structure CoreArithmeticNs444 (p : WittSubspaceNs422 𝓛) : Prop where
  inj : (𝓛.ψ p.sum_eq_lem_20).Injective
  cell : ∀ o g q, 𝓛.ψ p.sum_eq_lem_20 o = (g, .inl q) → p.IsCoreArithmeticExistsPred54 (o.1, .inl o.2) = some q.1

lemma core_arithmetic_eq_lem_18000 (hp : p.ConvexMeasureSitesNs2) (hψ : 𝓛.IsInjAbsLePred4) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.CoreArithmeticNs444 := by
  have h := hψ p.sum_eq_lem_20 (fun γ => by
      convert hp.2.2.2.2 γ using 2
      ext o
      simp [core_arithmetic_iff_lem_330 hp hb])
    fun o => by
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
      rw [(core_arithmetic_iff_lem_330 hp hb o d).2 hd]
      exact d.2
  exact ⟨h.1, fun o g q hq => (core_arithmetic_iff_lem_330 hp hb o q.1).1 (h.2 o g q hq)⟩

variable {c : Fin (𝓛.H + 1)} {g : BitHypercube 𝓛.T} {n : 𝓛.MatrixLinearNs1586}

lemma core_arithmetic_iff_lem_310 {s : 𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906} : p.coreArithmeticDef_64 c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma core_arithmetic_iff_lem_912 (hψ : p.CoreArithmeticNs444) {q : Fin 𝓛.π} : p.coreArithmeticDef_64 c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.sum_eq_lem_20 o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [coreArithmeticDef_64, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h.choose_spec, rfl⟩
    · rintro ⟨o, ho, rfl⟩
      rw [hψ.inj (h.choose_spec.trans ho.symm)]
  · simp only [false_iff]
    rintro ⟨o, ho, -⟩
    exact h ⟨o, ho⟩

lemma core_arithmetic_iff_lem_122 (hψ : p.CoreArithmeticNs444) {r : Fin 𝓛.CombinatoricsGraphNs470} : p.coreArithmeticDef_64 c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.sum_eq_lem_20 o = (g, .inr r) ∧ p.IsCoreArithmeticExistsPred54 (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [coreArithmeticDef_64, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h.choose_spec.1, h.choose_spec.2, rfl⟩
    · rintro ⟨o, ho, -, rfl⟩
      rw [hψ.inj (h.choose_spec.1.trans ho.symm)]
  · simp only [false_iff]
    rintro ⟨o, ho, hc, -⟩
    exact h ⟨o, ho, hc⟩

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
  · obtain ⟨g, _ | q | r | u⟩ := i
    · simp at hi
    · rw [core_arithmetic_iff_lem_912 hψ]
      rintro ⟨o, ho, rfl⟩
      exact ⟨by simp [coreArithmeticDef_1678, ho], hψ.cell o g (c, q) ho⟩
    · rw [core_arithmetic_iff_lem_122 hψ]
      rintro ⟨o, ho, hc, rfl⟩
      exact ⟨by simp [coreArithmeticDef_1678, ho], hc⟩
    · rw [core_arithmetic_iff_lem_570]
      rintro ⟨hc, rfl⟩
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, w | u⟩ := n
    · rcases hk : 𝓛.ψ p.sum_eq_lem_20 (g, w) with ⟨g', ⟨d, q⟩ | r⟩
      · obtain rfl : d = c := Option.some_inj.1 ((hψ.cell _ _ _ hk).symm.trans hc)
        simp only [coreArithmeticDef_1678, Sum.elim_inl, hk, Sum.map_inl]
        exact (core_arithmetic_iff_lem_912 hψ).2 ⟨(g, w), hk, rfl⟩
      · simp only [coreArithmeticDef_1678, Sum.elim_inl, hk, Sum.map_inr]
        exact (core_arithmetic_iff_lem_122 hψ).2 ⟨(g, w), hk, hc, rfl⟩
    · exact core_arithmetic_iff_lem_570.2 ⟨hc, rfl⟩

lemma core_arithmetic_eq_lem_23756 (hp : p.ConvexMeasureSitesNs2) (hψ : p.CoreArithmeticNs444) (i k : BitHypercube 𝓛.T × 𝓛.MatrixLinearNs2282) (hi : p.coreArithmeticDef_64 c i.1 i.2 = some n)
    (hk : p.coreArithmeticDef_64 c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · obtain ⟨g', s' | _⟩ := k
      · obtain ⟨h1, h2⟩ := hp.1 n _ _ _ _ hi hk
        have hg : g = g' := congrArg Prod.fst h1
        have hs : s = s' := Prod.ext (congrArg (fun x => x.2.2) h1) h2
        subst hg hs
        rfl
      · simp at e
    · simp at h
  · rw [((core_arithmetic_iff_lem_716 hψ h).1 hi).1, ((core_arithmetic_iff_lem_716 hψ ((not_congr e).1 h)).1 hk).1]

lemma core_arithmetic_iff_lem_536 (hp : p.ConvexMeasureSitesNs2) (hψ : p.CoreArithmeticNs444) (i : BitHypercube 𝓛.T × 𝓛.MatrixLinearNs2282) (hi : p.coreArithmeticDef_64 c i.1 i.2 = some n) :
    ∃ k : BitHypercube 𝓛.T × 𝓛.MatrixLinearNs2282, p.coreArithmeticDef_64 c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · have hc := (core_arithmetic_iff_lem_944 hp).2 ⟨g, s.1, s.2, hi⟩
      exact ⟨p.coreArithmeticDef_1678 n, (core_arithmetic_iff_lem_716 hψ abs_eq_lem_410).2 ⟨rfl, hc⟩, by simp [abs_eq_lem_410]⟩
    · simp at h
  · obtain ⟨g, k, s, hs⟩ := (core_arithmetic_iff_lem_944 hp).1 ((core_arithmetic_iff_lem_716 hψ h).1 hi).2
    exact ⟨(g, .inl (k, s)), hs, by simp [h]⟩
end WittSubspaceNs422

end
end PlacedTensorLiouville.PlaquetteModels
