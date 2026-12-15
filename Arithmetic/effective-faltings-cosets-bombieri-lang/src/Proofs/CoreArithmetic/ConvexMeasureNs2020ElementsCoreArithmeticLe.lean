module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart2

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2020
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub ConvexMeasureNs826

section Elements
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι : Type} [Fintype ι]

theorem core_arithmetic_le_lem_2282 (f : M.matrixLinearDef_1282) {A B : M.Sub ι} (h : A ≤ B) : A.matrixLinearDef_58 f ≤ B.matrixLinearDef_58 f :=
  (submodule_eq_lem_330 f).monotone_l h

theorem core_arithmetic_le_lem_4740 (f : M.matrixLinearDef_1282) (A : M.Sub ι) : A.matrixLinearDef_58 (-f) = A.matrixLinearDef_58 f := by
  have le : ∀ g : M.matrixLinearDef_1282, A.matrixLinearDef_58 (-g) ≤ A.matrixLinearDef_58 g := by
    rintro g _ ⟨x, hx, rfl⟩
    exact (A.matrixLinearDef_58 g).1.neg_mem ⟨x, hx, rfl⟩
  exact le_antisymm (le f) (by simpa using le (-f))

theorem core_arithmetic_iff_lem_656 (f g : M.matrixLinearDef_1282) : (⊤ : M.Sub ι).matrixLinearDef_58 (f * g) ≤ (⊤ : M.Sub ι).matrixLinearDef_58 f := by
  rw [matrix_linear_eq_lem_2128]
  exact core_arithmetic_le_lem_2282 f le_top

theorem core_arithmetic_iff_lem_976 {f : M.matrixLinearDef_1282} : (⊤ : M.Sub Unit).matrixLinearDef_58 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ matrix_linear_le_lem_1668 ⊤⟩
  exact congrFun (submodule_iff_lem_2.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()

theorem core_arithmetic_mem_lem_770 (f : M.matrixLinearDef_1282) : (⊤ : M.Sub ι).matrixLinearDef_58 f = ((⊤ : M.Sub Unit).matrixLinearDef_58 f).pow ι := by
  rw [← matrix_eq_lem_1242, matrix_linear_le_lem_1510]

theorem core_arithmetic_eq_lem_3068 {e : M.matrixLinearDef_1282} (he : e * e = e) {x : ι → M.W} (hx : x ∈ ((⊤ : M.Sub ι).matrixLinearDef_58 e).1)
    (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem core_arithmetic_eq_zero_lem_524 {e e' : M.matrixLinearDef_1282} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).matrixLinearDef_58 e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem core_arithmetic_eq_lem_17122 {e e' : M.matrixLinearDef_1282} (he : e * e = e) (matrix_linear_eq_zero_lem_1192 : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : (⊤ : M.Sub ι).matrixLinearDef_58 (e + e') = (⊤ : M.Sub ι).matrixLinearDef_58 e ⊔ (⊤ : M.Sub ι).matrixLinearDef_58 e' ∧
      (⊤ : M.Sub ι).matrixLinearDef_58 e ⊓ (⊤ : M.Sub ι).matrixLinearDef_58 e' = ⊥ := by
  refine ⟨le_antisymm (submodule_matrix_le_lem_6 e e' ⊤) (sup_le ?_ ?_), bot_unique fun x hx => submodule_iff_lem_2.2 (funext fun i => ?_)⟩
  · simpa only [add_mul, he, h', add_zero] using core_arithmetic_iff_lem_656 (ι := ι) (e + e') e
  · simpa only [add_mul, matrix_linear_eq_zero_lem_1192, h, zero_add] using core_arithmetic_iff_lem_656 (ι := ι) (e + e') e'
  · exact (core_arithmetic_eq_lem_3068 he hx.1 i).symm.trans (core_arithmetic_eq_zero_lem_524 h hx.2 i)

theorem core_arithmetic_eq_of_inj_lem_78 {f : M.matrixLinearDef_1282} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ IsMatrixLinearIffPred130 f ⊥ = ⊥ :=
  bot_unique fun _ hx => submodule_iff_lem_2.2 <| funext fun i =>
    hf ((congrFun (submodule_iff_lem_2.1 (matrix_linear_iff_lem_148.1 hx.2)) i).trans (map_zero f.1).symm)

theorem core_arithmetic_iff_lem_288 (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.matrixLinearDef_1282, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  choose p mem fst using total
  have value : ∀ x ∈ Γ.1, x (.inr ()) = p (x (.inl ())) (.inr ()) := fun x hx =>
    sub_eq_zero.1 (single _ (Γ.1.sub_mem hx (mem _)) (sub_eq_zero.2 (fst _).symm))
  let f : M.W →ₗ[R] M.W :=
    { toFun w := p w (.inr ())
      map_add' v w := by
        have := value _ (Γ.1.add_mem (mem v) (mem w))
        rw [Pi.add_apply, Pi.add_apply, fst, fst] at this
        exact this.symm
      map_smul' c w := by
        have := value _ (Γ.1.smul_mem c (mem w))
        rw [Pi.smul_apply, Pi.smul_apply, fst] at this
        exact this.symm }
  have graph : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ())) := fun x => ⟨value x, fun h => by
    have statement_type_bridge : x = p (x (.inl ())) := funext fun
      | .inl () => (fst _).symm
      | .inr () => h
    exact statement_type_bridge ▸ mem _⟩
  exact ⟨⟨f, Γ.1, Γ.2, graph⟩, graph⟩

theorem core_arithmetic_eq_lem_18762 (f : M.matrixLinearDef_1282) : (matrix_linear_prop_lem_2 f).map (IsCoreArithmeticExistsPred526 R Sum.inl) = (⊤ : M.Sub Unit) :=
  top_unique fun y _ => matrix_linear_iff_lem_948.2 ⟨Sum.elim y fun _ => f.1 (y ()), matrix_linear_iff_lem_18.2 rfl, rfl⟩

theorem core_arithmetic_eq_lem_23844 (f g : M.matrixLinearDef_1282) :
    (matrix_linear_prop_lem_2 f ⊓ matrix_linear_prop_lem_2 g).map (IsCoreArithmeticExistsPred526 R Sum.inl) = (⊥ : M.Sub Unit).IsMatrixLinearIffPred130 (f - g) := by
  refine Sub.ext fun y => matrix_linear_iff_lem_948.trans ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact submodule_iff_lem_2.2 (funext fun _ => sub_eq_zero.2 ((matrix_linear_iff_lem_18.1 hx.1).symm.trans (matrix_linear_iff_lem_18.1 hx.2)))
  · exact ⟨Sum.elim y fun _ => f.1 (y ()), ⟨matrix_linear_iff_lem_18.2 rfl, matrix_linear_iff_lem_18.2
      (sub_eq_zero.1 (congrFun (submodule_iff_lem_2.1 (matrix_linear_iff_lem_148.1 hy)) ()))⟩, rfl⟩
end Elements

section h_step_hyp_42970
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι : Type} [Fintype ι]

theorem core_arithmetic_le_lem_4348 (A B : M.Sub ι) : matrixLinearDef_900 (A ⊔ B) ≤ matrixLinearDef_900 A + matrixLinearDef_900 B := by
  linarith [convex_measure_eq_lem_6674 A B, matrix_le_lem_220 (A ⊓ B)]

theorem core_arithmetic_le_lem_484 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (S : M.Sub ι) : matrixLinearDef_900 (M := M) (S.matrixLinearDef_58 f) ≤ matrixLinearDef_900 S := by
  linarith [convex_measure_eq_lem_1664 f S, matrix_le_lem_220 (M := M) (S ⊓ IsMatrixLinearIffPred130 f ⊥)]

theorem core_arithmetic_prop_of_inj_lem_16 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : Function.Injective f.1) (S : M.Sub ι) :
    matrixLinearDef_900 (M := M) (S.matrixLinearDef_58 f) = matrixLinearDef_900 S := by
  rw [convex_measure_eq_lem_1664 f S, core_arithmetic_eq_of_inj_lem_78 hf, convex_measure_eq_zero_lem_754, add_zero]

theorem core_arithmetic_iff_lem_298 (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : matrixLinearDef_900 (Γ.map (IsCoreArithmeticExistsPred526 R Sum.inl) : M.Sub Unit) = M.mass_2)
    (h₂ : matrixLinearDef_900 Γ = M.mass_2) : ∃ f : M.toCoreArithmeticNs170.matrixLinearDef_1282, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have combinatorics_graph_eq_lem_462 : (Γ.map (IsCoreArithmeticExistsPred526 R Sum.inl) : M.Sub Unit) = ⊤ := CoreArithmeticExtendNs4.convex_measure_le_lem_2720 (L := M.Sub Unit) h₁.ge
  have split := convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 R (Sum.inl : Unit → Unit ⊕ Unit)) Γ
  have ker : Γ ⊓ Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (L := M.Sub (Unit ⊕ Unit)) (by rw [convex_measure_eq_lem_1920]; linarith)
  refine core_arithmetic_iff_lem_288 Γ (fun w => ?_) fun x hx h => ?_
  · obtain ⟨x, hx, e⟩ := matrix_linear_iff_lem_948.1 (combinatorics_graph_eq_lem_462.ge (submodule_iff_lem_4 fun _ => w))
    exact ⟨x, hx, congrFun e ()⟩
  · exact congrFun (submodule_iff_lem_2.1 (ker.le ⟨hx, matrix_linear_iff_lem_450.2 (submodule_iff_lem_2.2 (funext fun _ => h))⟩)) _

theorem core_arithmetic_eq_lem_6532 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ matrix_linear_prop_lem_2 f) :
    matrixLinearDef_900 (G.map (IsCoreArithmeticExistsPred526 R Sum.inl) : M.Sub Unit) = matrixLinearDef_900 G := by
  have ker : G ⊓ Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := bot_unique fun x hx => by
    have fst : x (.inl ()) = 0 := congrFun (submodule_iff_lem_2.1 (matrix_linear_iff_lem_450.1 hx.2)) ()
    refine submodule_iff_lem_2.2 (funext fun
      | .inl () => fst
      | .inr () => by rw [matrix_linear_iff_lem_18.1 (h hx.1), fst, map_zero]; rfl)
  rw [convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 R (Sum.inl : Unit → Unit ⊕ Unit)) G, ker, convex_measure_eq_zero_lem_754, add_zero]

theorem core_arithmetic_eq_lem_23932 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : matrixLinearDef_900 (M := M) (matrix_linear_prop_lem_2 f) = M.mass_2 := by
  rw [← core_arithmetic_eq_lem_6532 le_rfl, core_arithmetic_eq_lem_18762, ConvexMeasureNs826.mass_2]

theorem core_arithmetic_eq_lem_16164 (f g : M.toCoreArithmeticNs170.matrixLinearDef_1282) : ConvexMeasureNs2062.convexMeasureDef_34 (L := M.Sub (Unit ⊕ Unit)) (matrix_linear_prop_lem_2 f) (matrix_linear_prop_lem_2 g) =
    2 * matrixLinearDef_900 ((⊤ : M.Sub Unit).matrixLinearDef_58 (f - g) : M.Sub Unit) := by
  have meet := core_arithmetic_eq_lem_6532 (M := M) (inf_le_left : matrix_linear_prop_lem_2 f ⊓ matrix_linear_prop_lem_2 g ≤ matrix_linear_prop_lem_2 f)
  have matrix_linear_exists_of_matrix_lem_30 := convex_measure_eq_lem_6674 (M := M) (matrix_linear_prop_lem_2 f) (matrix_linear_prop_lem_2 g)
  have rank := convex_measure_eq_lem_1664 (f - g) (⊤ : M.Sub Unit)
  rw [core_arithmetic_eq_lem_23844] at meet
  rw [core_arithmetic_eq_lem_23932, core_arithmetic_eq_lem_23932, ConvexMeasureNs826.mass_2] at matrix_linear_exists_of_matrix_lem_30
  rw [top_inf_eq] at rank
  rw [ConvexMeasureNs2062.convexMeasureDef_34, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920]
  linarith

theorem card_le_lem_862 (f g : M.toCoreArithmeticNs170.matrixLinearDef_1282) (S : M.Sub ι) : ConvexMeasureNs2062.rel (S.matrixLinearDef_58 f : M.Sub ι) (S.matrixLinearDef_58 g) ≤
    Fintype.card ι * matrixLinearDef_900 ((⊤ : M.Sub Unit).matrixLinearDef_58 (f - g) : M.Sub Unit) := by
  have le : S.matrixLinearDef_58 f ≤ S.matrixLinearDef_58 g ⊔ (⊤ : M.Sub ι).matrixLinearDef_58 (f - g) := by
    have := submodule_matrix_le_lem_6 g (f - g) S
    rw [add_sub_cancel] at this
    exact this.trans (sup_le_sup_left (core_arithmetic_le_lem_2282 _ le_top) _)
  have := (core_arithmetic_le_lem_1328 (M := M) (sup_le le le_sup_left)).trans (core_arithmetic_le_lem_4348 _ _)
  rw [core_arithmetic_mem_lem_770, card_eq_lem_550] at this
  rw [ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920]
  linarith

theorem tendsto_eq_lem_416 (f : ℕ → M.toCoreArithmeticNs170.matrixLinearDef_1282)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, matrixLinearDef_900 (Sub.matrixLinearDef_58 (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toCoreArithmeticNs170.matrixLinearDef_1282, Tendsto (fun n => matrixLinearDef_900 (Sub.matrixLinearDef_58 (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, lim⟩ := ConvexMeasureNs2062.tendsto_eq_lem_416 (L := M.Sub (Unit ⊕ Unit)) (fun n => matrix_linear_prop_lem_2 (f n)) fun ε hε =>
    (h _ (half_pos hε)).imp fun N hN m hm n hn => by linarith [core_arithmetic_eq_lem_16164 (f m) (f n), hN m hm n hn]
  have length : matrixLinearDef_900 Γ = M.mass_2 := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => ?_)).symm
    simpa only [convex_measure_eq_lem_1920, core_arithmetic_eq_lem_23932] using ConvexMeasureNs2062.abs_le_lem_772 (L := M.Sub _) (matrix_linear_prop_lem_2 (f n)) Γ
  have combinatorics_graph_eq_lem_462 : matrixLinearDef_900 (Γ.map (IsCoreArithmeticExistsPred526 R Sum.inl) : M.Sub Unit) = M.mass_2 := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => le_trans ?_ (matrix_le_lem_242 (IsCoreArithmeticExistsPred526 R Sum.inl) _ Γ))).symm
    rw [core_arithmetic_eq_lem_18762]
    exact ConvexMeasureNs2062.abs_le_lem_772 (L := M.Sub Unit) ⊤ (Γ.map (IsCoreArithmeticExistsPred526 R Sum.inl))
  obtain ⟨g, hg⟩ := core_arithmetic_iff_lem_298 Γ combinatorics_graph_eq_lem_462 length
  obtain rfl : Γ = matrix_linear_prop_lem_2 g := Sub.ext fun x => (hg x).trans matrix_linear_iff_lem_18.symm
  simp only [core_arithmetic_eq_lem_16164] at lim
  exact ⟨g, by simpa using lim.const_mul 2⁻¹⟩
end h_step_hyp_42970

end PlacedTensorLiouville.ConvexMeasureNs2020
