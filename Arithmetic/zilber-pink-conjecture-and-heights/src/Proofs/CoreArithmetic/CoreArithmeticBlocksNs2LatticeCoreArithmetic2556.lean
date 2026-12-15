module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExtendCoreArithmeticEq

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticBlocksNs2
open ConvexMeasureNs2062 CoreArithmeticNs170 ConvexMeasureNs826
open OrderDual (ofDual toDual)
universe u

@[reducible] private def coreArithmeticDef_2556 (L : Type*) [Lattice L] [ConvexMeasureNs2062 L] : ConvexMeasureNs2062 Lᵒᵈ where
  val a := -val (ofDual a)
  matrix_linear_exists_of_matrix_lem_30 a b := by
    rw [← neg_add, ← neg_add, ← ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (ofDual a), add_comm]; rfl
  strict a b h := neg_lt_neg (ConvexMeasureNs2062.strict (show ofDual b < ofDual a from h))
  up a ha := fun ⟨m, hm⟩ =>
    let ⟨c, hc, ht⟩ := ConvexMeasureNs2062.down (fun n => ofDual (a n)) (fun _ _ h => ha h)
      ⟨-m, by rintro _ ⟨n, rfl⟩; exact neg_le.1 (hm ⟨n, rfl⟩)⟩
    ⟨toDual c, hc, ht.neg⟩
  down a ha := fun ⟨m, hm⟩ =>
    let ⟨c, hc, ht⟩ := ConvexMeasureNs2062.up (fun n => ofDual (a n)) (fun _ _ h => ha h)
      ⟨-m, by rintro _ ⟨n, rfl⟩; exact le_neg.1 (hm ⟨n, rfl⟩)⟩
    ⟨toDual c, hc, ht.neg⟩

section Lattice
variable {L L' : Type*} [Lattice L] [ConvexMeasureNs2062 L] [Lattice L'] [ConvexMeasureNs2062 L'] {P : L → L' → Prop}

theorem tendsto_le_lem_62 (iso : ∀ {a a' b b'}, P a a' → P b b' → convexMeasureDef_34 a' b' = convexMeasureDef_34 a b)
    (dense : ∀ a, a ∈ core_arithmetic_eq_lem_154 {b | ∃ b', P b b'}) (a : L) :
    ∃ c : L', ∀ x x', P x x' → convexMeasureDef_34 c x' ≤ convexMeasureDef_34 a x := by
  choose b hb hd using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) (by positivity)
  choose b' hP using hb
  have hda : Tendsto (fun n => convexMeasureDef_34 a (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := ConvexMeasureNs2062.tendsto_eq_lem_416 b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hda.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hP m) (hP n)]
    linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (b m) a (b n), ConvexMeasureNs2062.convex_measure_le_lem_2826 (b m) a, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ge_of_tendsto' (f := fun n => convexMeasureDef_34 (b' n) c + convexMeasureDef_34 a (b n) + convexMeasureDef_34 a x)
    (by simpa using (hc.add hda).add_const (convexMeasureDef_34 a x)) fun n => ?_⟩
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 c (b' n) x', ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (b n) a x, ConvexMeasureNs2062.convex_measure_le_lem_2826 c (b' n),
    ConvexMeasureNs2062.convex_measure_le_lem_2826 (b n) a, iso (hP n) hx]

theorem core_arithmetic_eq_of_abs_lem_36 (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b'))
    (dense : ∀ a, a ∈ core_arithmetic_eq_lem_154 {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  let _ := coreArithmeticDef_2556 L
  let _ := coreArithmeticDef_2556 L'
  obtain ⟨f, hfP, hfv, h_step_hyp_60134⟩ := ConvexMeasureNs2062.convex_measure_nonempty_lem (L := Lᵒᵈ) (L' := L'ᵒᵈ)
    (P := fun a a' => P (ofDual a) (ofDual a')) (fun h => congrArg Neg.neg (val_eq h))
    sup fun a ε hε => by
      obtain ⟨b, ⟨b', hb⟩, h⟩ := dense (ofDual a) ε hε
      exact ⟨toDual b, ⟨toDual b', hb⟩, (neg_sub_neg _ _).trans_lt h⟩
  let g : SupHom L L' := ⟨fun a => ofDual (f (toDual a)), fun a b => h_step_hyp_60134 (toDual a) (toDual b)⟩
  have core_arithmetic_eq_lem_15176 : ∀ a, val (g a) = val a := fun a => neg_inj.1 (hfv (toDual a))
  refine ⟨⟨g, fun a b => ConvexMeasureNs2062.convex_measure_le_lem_460
    (le_inf (OrderHomClass.mono g inf_le_left) (OrderHomClass.mono g inf_le_right)) ?_⟩,
    fun a a' h => congrArg ofDual (hfP _ _ h), core_arithmetic_eq_lem_15176⟩
  show val (g a ⊓ g b) ≤ val (g (a ⊓ b))
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (g a) (g b), ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 a b, core_arithmetic_eq_lem_15176 a, core_arithmetic_eq_lem_15176 b, core_arithmetic_eq_lem_15176 (a ⊔ b), core_arithmetic_eq_lem_15176 (a ⊓ b),
    congrArg (val (L := L')) (SupHomClass.map_sup g a b)]
end Lattice

variable {R : Type} [CommRing R] {N N' : ConvexMeasureNs826.{u} R}

theorem core_arithmetic_eq_of_matrix_lem_142 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    matrixLinearDef_900 (B.tensorLiouvilleDef_10 t : N.Sub ι) =
      matrixLinearDef_900 (⊤ : N.Sub ι) + matrixLinearDef_900 B - matrixLinearDef_900 ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have h1 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t (B.tensorLiouvilleDef_10 t : N.Sub ι)
  have h2 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t (⊤ : N.Sub ι)
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, inf_of_le_right (CoreArithmeticNs170.Sub.matrix_le_lem_8 t bot_le)] at h1
  rw [top_inf_eq] at h2
  linarith [ConvexMeasureNs826.convex_measure_eq_lem_6674 ((⊤ : N.Sub ι).map t) B]

theorem core_arithmetic_prop_of_matrix_abs_lem_2 {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (matrix_linear_eq_lem_11716 : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → matrixLinearDef_900 A' = matrixLinearDef_900 A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'},
      P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ core_arithmetic_eq_lem_154 {B | ∃ B', P ι B B'}) :
    ∃ χ : N.toCoreArithmeticNs170.Hom N'.toCoreArithmeticNs170, ConvexMeasureNs748 χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  have key : ∀ (ι : Type) [Fintype ι], ∃ f : BoundedLatticeHom (N.Sub ι) (N'.Sub ι),
      (∀ A A', P ι A A' → f A = A') ∧ ∀ A, val (f A) = val A := fun ι _ =>
    let ⟨f, hP, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_eq_of_abs_lem_36 (P := P ι) (fun h => by simpa [convex_measure_eq_lem_1920] using matrix_linear_eq_lem_11716 h)
      sup (dense ι)
    ⟨⟨f, hP _ _ (top ι), CoreArithmeticExtendNs4.convex_measure_le_lem_4276 ((core_arithmetic_eq_lem_15176 ⊥).trans ((convex_measure_eq_lem_1920 _).trans ConvexMeasureNs826.convex_measure_eq_zero_lem_754)).le⟩,
      hP, core_arithmetic_eq_lem_15176⟩
  choose F hP core_arithmetic_eq_lem_15176 using key
  have hlg : ∀ (ι : Type) [Fintype ι] A, matrixLinearDef_900 (F ι A) = matrixLinearDef_900 A := fun ι _ A => by
    simpa [convex_measure_eq_lem_1920] using core_arithmetic_eq_lem_15176 ι A
  have mvpoly_poly_coeff_eq_lem_106 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      F κ (A.map t) = (F ι A).map t := fun t => ConvexMeasureNs2062.core_arithmetic_eq_lem_12112 (dense _)
    (fun A B => (ConvexMeasureNs2062.core_arithmetic_le_of_matrix_lem_52 (OrderHomClass.mono _) (core_arithmetic_eq_lem_15176 _) _ _).trans (ConvexMeasureNs826.matrix_le_lem_242 t A B))
    (fun A B => (ConvexMeasureNs826.matrix_le_lem_242 t _ _).trans (ConvexMeasureNs2062.core_arithmetic_le_of_matrix_lem_52 (OrderHomClass.mono _) (core_arithmetic_eq_lem_15176 _) A B))
    fun A ⟨A', h⟩ => by rw [hP _ A A' h, hP _ _ _ (map t h)]
  have hcomap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      F ι (B.tensorLiouvilleDef_10 t) = (F κ B).tensorLiouvilleDef_10 t := fun t B => by
    refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 ((CoreArithmeticNs170.Sub.matrix_le_lem_10 t _).trans ?_) (le_of_eq ?_)
    · rw [← mvpoly_poly_coeff_eq_lem_106]; exact CoreArithmeticNs170.Sub.matrix_le_lem_8 t (OrderHomClass.mono _ (CoreArithmeticNs170.Sub.matrix_le_lem_4 t B))
    · rw [hlg, core_arithmetic_eq_of_matrix_lem_142, core_arithmetic_eq_of_matrix_lem_142, ← hlg _ B, ← hlg _ ⊤, ← hlg _ (_ ⊔ B), SupHomClass.map_sup, mvpoly_poly_coeff_eq_lem_106,
      TopHomClass.map_top]
  exact ⟨⟨F, mvpoly_poly_coeff_eq_lem_106, hcomap⟩, hlg, hP⟩

end PlacedTensorLiouville.CoreArithmeticBlocksNs2
