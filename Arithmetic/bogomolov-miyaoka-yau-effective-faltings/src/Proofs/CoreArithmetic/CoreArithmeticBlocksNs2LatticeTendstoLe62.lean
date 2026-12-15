module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExtendCoreArithmeticLe

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticBlocksNs2
open ConvexMeasureNs2062 CoreArithmeticNs170 ConvexMeasureNs826
universe u

section Lattice
variable {L L' : Type*} [Lattice L] [ConvexMeasureNs2062 L] [Lattice L'] [ConvexMeasureNs2062 L'] {P : L → L' → Prop}

theorem tendsto_le_lem_62 (iso : ∀ {a a' b b'}, P a a' → P b b' → convexMeasureDef_34 a' b' = convexMeasureDef_34 a b)
    (dense : ∀ a, a ∈ core_arithmetic_eq_lem_154 {b | ∃ b', P b b'}) (a : L) : ∃ c : L', ∀ x x', P x x' → convexMeasureDef_34 c x' ≤ convexMeasureDef_34 a x := by
  choose b hb sum_ne_zero_of_abs_lem using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := tendsto_eq_lem_416 b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hb' m) (hb' n)]
    linarith [convex_measure_eq_zero_lem_780 (b m) a (b n), convex_measure_le_lem_2826 (b m) a, sum_ne_zero_of_abs_lem m, sum_ne_zero_of_abs_lem n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (convexMeasureDef_34 a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [iso (hb' n) hx, convex_measure_eq_zero_lem_780 c (b' n) x', convex_measure_le_lem_2826 c (b' n), convex_measure_eq_zero_lem_780 (b n) a x, convex_measure_le_lem_2826 (b n) a, sum_ne_zero_of_abs_lem n]

theorem core_arithmetic_eq_of_abs_lem_36 (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b')) (dense : ∀ a, a ∈ core_arithmetic_eq_lem_154 {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  have iso : ∀ {a a' b b'}, P a a' → P b b' → convexMeasureDef_34 a' b' = convexMeasureDef_34 a b := fun {a a' b b'} ha hb => by
    simp only [convexMeasureDef_34]
    linarith [matrix_linear_exists_of_matrix_lem_30 a b, matrix_linear_exists_of_matrix_lem_30 a' b', val_eq ha, val_eq hb, val_eq (sup ha hb)]
  choose f hf using tendsto_le_lem_62 iso dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    convex_measure_eq_lem_270 (le_antisymm ((hf a a a' h).trans_eq (convex_measure_eq_zero_lem_548 a)) (convex_measure_le_lem_3026 _ _))
  have IsSumZmodLePred8 : ∀ a b, convexMeasureDef_34 (f a) (f b) ≤ convexMeasureDef_34 a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, sum_ne_zero_of_abs_lem⟩ := dense b (ε / 2) (half_pos hε)
    linarith [convex_measure_eq_zero_lem_780 (f a) x' (f b), convex_measure_le_lem_2826 x' (f b), hf a x x' hx, hf b x x' hx, convex_measure_eq_zero_lem_780 a b x]
  have zmodDef_48 : ∀ a, val (f a) = val a := fun a => by
    refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, sum_ne_zero_of_abs_lem⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_le_lem_772 (f a) x')
    have h₂ := abs_le.1 (abs_le_lem_772 a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  have hsup : ∀ a b, f (a ⊔ b) = f a ⊔ f b := fun a b => by
    refine core_arithmetic_eq_lem_12112 dense (f := fun a => f (a ⊔ b)) (g := fun a => f a ⊔ f b)
      (fun _ _ => (IsSumZmodLePred8 _ _).trans (convex_measure_le_lem_3904 ..)) (fun _ _ => (convex_measure_le_lem_3904 ..).trans (IsSumZmodLePred8 _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [sup_comm a, sup_comm (f a)]
    refine core_arithmetic_eq_lem_12112 dense (f := fun b => f (b ⊔ a)) (g := fun b => f b ⊔ f a)
      (fun _ _ => (IsSumZmodLePred8 _ _).trans (convex_measure_le_lem_3904 ..)) (fun _ _ => (convex_measure_le_lem_3904 ..).trans (IsSumZmodLePred8 _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (sup hb ha), ext _ _ ha, ext _ _ hb]
  have mono : Monotone f := OrderHomClass.mono (⟨f, hsup⟩ : SupHom L L')
  refine ⟨⟨⟨f, hsup⟩, fun a b => convex_measure_le_lem_460 (mono.map_inf_le a b) ?_⟩, ext, zmodDef_48⟩
  have h := matrix_linear_exists_of_matrix_lem_30 (f a) (f b)
  rw [← hsup, zmodDef_48, zmodDef_48, zmodDef_48] at h
  change val (f a ⊓ f b) ≤ val (f (a ⊓ b))
  linarith [zmodDef_48 (a ⊓ b), matrix_linear_exists_of_matrix_lem_30 a b]
end Lattice

variable {R : Type} [CommRing R] {N N' : ConvexMeasureNs826.{u} R}

theorem core_arithmetic_eq_of_matrix_lem_142 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    matrixLinearDef_900 (B.tensorLiouvilleDef_10 t : N.Sub ι) = matrixLinearDef_900 (⊤ : N.Sub ι) + matrixLinearDef_900 B - matrixLinearDef_900 ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have e := congrArg ENNReal.toReal (N.rel_map t ⊤ B)
  rw [core_arithmetic_le_lem_3296 le_sup_right, core_arithmetic_le_lem_3296 le_top] at e
  linarith

theorem core_arithmetic_prop_of_matrix_abs_lem_2 {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (matrix_linear_eq_lem_11716 : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → matrixLinearDef_900 A' = matrixLinearDef_900 A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'}, P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ core_arithmetic_eq_lem_154 {B | ∃ B', P ι B B'}) :
    ∃ χ : N.toCoreArithmeticNs170.Hom N'.toCoreArithmeticNs170, ConvexMeasureNs748 χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  choose f ext hlg using fun (ι : Type) [Fintype ι] =>
    core_arithmetic_eq_of_abs_lem_36 (L := N.Sub ι) (L' := N'.Sub ι) (P := P ι) matrix_linear_eq_lem_11716 sup (dense ι)
  replace hlg : ∀ ι [Fintype ι] (A : N.Sub ι), matrixLinearDef_900 (f ι A) = matrixLinearDef_900 A := hlg
  have IsSumZmodLePred8 : ∀ ι [Fintype ι] (A B : N.Sub ι), convexMeasureDef_34 (f ι A) (f ι B) ≤ convexMeasureDef_34 A B := fun ι _ =>
    core_arithmetic_le_of_matrix_lem_52 (OrderHomClass.mono (f ι)) (hlg ι)
  have mvpoly_poly_coeff_eq_lem_106 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      f κ (A.map t) = (f ι A).map t := fun {ι κ} _ _ t => by
    refine core_arithmetic_eq_lem_12112 (L := N.Sub ι) (L' := N'.Sub κ) (dense ι) (fun A B => ?_) (fun A B => ?_) ?_
    · exact (IsSumZmodLePred8 κ (A.map t) (B.map t)).trans (matrix_le_lem_242 t A B)
    · exact (matrix_le_lem_242 t (f ι A) (f ι B)).trans (IsSumZmodLePred8 ι A B)
    · rintro A ⟨A', h⟩
      rw [ext κ _ _ (map t h), ext ι _ _ h]
  have htop : ∀ ι [Fintype ι], f ι ⊤ = ⊤ := fun ι _ => ext ι _ _ (top ι)
  have hbot : ∀ ι [Fintype ι], f ι ⊥ = ⊥ := fun ι _ => CoreArithmeticExtendNs4.convex_measure_le_lem_4276 ((hlg ι ⊥).trans convex_measure_eq_zero_lem_754).le
  have hcomap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      f ι (B.tensorLiouvilleDef_10 t) = (f κ B).tensorLiouvilleDef_10 t := fun {ι κ} _ _ t B => by
    refine core_arithmetic_le_lem_3452 (Sub.matrix_iff_lem_18.1 ?_) (le_of_eq ?_)
    · rw [← mvpoly_poly_coeff_eq_lem_106]
      exact OrderHomClass.mono (f κ) (Sub.matrix_le_lem_4 t B)
    · have e : f κ ((⊤ : N.Sub ι).map t ⊔ B) = (⊤ : N'.Sub ι).map t ⊔ f κ B := by
        rw [← htop, ← mvpoly_poly_coeff_eq_lem_106]
        exact SupHomClass.map_sup (f κ) _ B
      rw [core_arithmetic_eq_of_matrix_lem_142, ← e, ← htop, hlg, hlg, hlg, hlg, core_arithmetic_eq_of_matrix_lem_142]
  exact ⟨⟨fun ι _ => ⟨f ι, htop ι, hbot ι⟩, mvpoly_poly_coeff_eq_lem_106, hcomap⟩, hlg, ext⟩

end PlacedTensorLiouville.CoreArithmeticBlocksNs2
