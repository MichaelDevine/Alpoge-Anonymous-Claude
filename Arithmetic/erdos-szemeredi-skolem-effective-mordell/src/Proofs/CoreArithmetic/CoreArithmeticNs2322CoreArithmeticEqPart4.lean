import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart2

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)

section CMFieldProperties
variable {α β : Type}

theorem core_arithmetic_eq_lem_17602 (g : α → β) (x y : ArtinGaloisJoinNs α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

theorem core_arithmetic_eq_lem_4292 (g : α → β) (x y : ArtinGaloisJoinNs α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

theorem core_arithmetic_eq_lem_23944 (g : α → β) (a : α) : (ArtinGaloisJoinNs.atom a).map g = ArtinGaloisJoinNs.atom (g a) := rfl

theorem core_arithmetic_eq_lem_13098 (g : α → β) (x₀ : ArtinGaloisJoinNs α) (l : List (ArtinGaloisJoinNs α)) :
    (ArtinGaloisJoinNs.coreArithmeticDef_104 x₀ l).map g = ArtinGaloisJoinNs.coreArithmeticDef_104 (x₀.map g) (l.map (ArtinGaloisJoinNs.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (ArtinGaloisJoinNs.inf (y.map g)) ih

theorem core_arithmetic_eq_lem_7822 (g : α → β) (x₀ : ArtinGaloisJoinNs α) (l : List (ArtinGaloisJoinNs α)) :
    (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l).map g = ArtinGaloisJoinNs.coreArithmeticDef_30 (x₀.map g) (l.map (ArtinGaloisJoinNs.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (ArtinGaloisJoinNs.sup (y.map g)) ih

theorem core_arithmetic_eq_lem_12908 {γ : Type} (g : α → ArtinGaloisJoinNs β) (h : β → γ) (x : ArtinGaloisJoinNs α) :
    (x.polynomial_rings_eq_lem_4 g).map h = x.polynomial_rings_eq_lem_4 fun a => (g a).map h :=
  ArtinGaloisJoinNs.abs_eq_lem_692 _ _ _
end CMFieldProperties

section CoreArithmeticNs3364
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (s : CoreArithmeticNs3364) {V V' : Type} [Zero V] [Zero V']
  (f : V → V') (hf : f 0 = 0)
include hf

theorem core_arithmetic_eq_lem_19796 (a : G.CoreArithmeticModNs dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.CoreArithmeticModNs dep V') := by
  unfold G.CoreArithmeticModNs.map
  rw [ha, hf]

theorem core_arithmetic_eq_lem_1984 : (G.CoreArithmeticNs3364.M dep s (V := V)).map (G.CoreArithmeticModNs.map f) = G.CoreArithmeticNs3364.M dep s (V := V') := by
  have h_log_le_hyp_288 : ∀ b, (G.CoreArithmeticNs3364.coreArithmeticDef_504 dep s b : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep V)).map (G.CoreArithmeticModNs.map f) = G.CoreArithmeticNs3364.coreArithmeticDef_504 dep s b := fun b =>
    congrArg₂ ArtinGaloisJoinNs.inf (congrArg ArtinGaloisJoinNs.atom (core_arithmetic_eq_lem_19796 f hf _ rfl))
      (congrArg ArtinGaloisJoinNs.atom (core_arithmetic_eq_lem_19796 f hf _ rfl))
  unfold G.CoreArithmeticNs3364.M
  generalize (Finset.univ : Finset (G.WittSubspaceNs122 dep)).toList = L
  cases L with
  | nil => exact congrArg ArtinGaloisJoinNs.atom (core_arithmetic_eq_lem_19796 f hf _ rfl)
  | cons b l =>
    rw [core_arithmetic_eq_lem_13098, h_log_le_hyp_288, List.map_map, show (ArtinGaloisJoinNs.map (G.CoreArithmeticModNs.map f) ∘ G.CoreArithmeticNs3364.coreArithmeticDef_504 dep s) = G.CoreArithmeticNs3364.coreArithmeticDef_504 dep s from
      funext h_log_le_hyp_288]

theorem core_arithmetic_eq_lem_21024 : (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := V)).map (G.CoreArithmeticModNs.map f) = G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := V') := by
  unfold G.CoreArithmeticNs3364.CoreArithmeticNs16
  rw [core_arithmetic_eq_lem_17602, core_arithmetic_eq_lem_1984 s f hf, core_arithmetic_eq_lem_7822, List.map_map, core_arithmetic_eq_lem_23944, core_arithmetic_eq_lem_19796 f hf _ rfl]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  exact congrArg ArtinGaloisJoinNs.atom (core_arithmetic_eq_lem_19796 f hf _ rfl)

theorem core_arithmetic_eq_lem_20360 {W : Type} (g : W → V) (a : Arithmetic2.CoreArithmeticNs2806 ι W) :
    (G.CoreArithmeticNs3364.S dep s (G.absDef_576 g a)).map (G.CoreArithmeticModNs.map f) = G.CoreArithmeticNs3364.S dep s (G.absDef_576 (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.absDef_576, G.CoreArithmeticNs3364.S]
    rw [core_arithmetic_eq_lem_4292, core_arithmetic_eq_lem_17602, core_arithmetic_eq_lem_1984 s f hf, core_arithmetic_eq_lem_21024 s f hf, core_arithmetic_eq_lem_23944]
    rfl
  | c ω γ =>
    simp only [G.absDef_576, G.CoreArithmeticNs3364.S]
    rw [core_arithmetic_eq_lem_4292, core_arithmetic_eq_lem_17602, core_arithmetic_eq_lem_1984 s f hf, core_arithmetic_eq_lem_21024 s f hf, core_arithmetic_eq_lem_23944, core_arithmetic_eq_lem_19796 f hf _ rfl]
    rfl
end CoreArithmeticNs3364

theorem zmod_eq_zero_lem_90 : IsPrimeZmodEqZeroPred := by
  intro T s p _ _ W ζ σ E y' h0 b x
  have hf : (fun v : ArtinGaloisNs1088 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) 0 = 0 := funext h0
  unfold G.zmodDef_250 up
  rw [core_arithmetic_eq_lem_12908]
  refine congrArg (ArtinGaloisJoinNs.eval _) (congrArg (fun F => ArtinGaloisJoinNs.polynomial_rings_eq_lem_4 F x) (funext fun a => ?_))
  exact (core_arithmetic_eq_lem_20360 s (fun v : ArtinGaloisNs1088 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) hf
    (fun v => ((v, b) : ArtinGaloisNs1088 T)) a).symm

theorem core_arithmetic_eq_zero_lem_798 : IsZmodEqZeroPred4 := by
  intro T Q J q y e p y' h_le_hyp_2188 hV hR l
  have hy : y T.o l = 0 := by rw [hV.zero]; rfl
  have he : e T.o l = 0 := by rw [hV.small T.o h_le_hyp_2188.zero]; rfl
  have h := hR T.o l
  rw [hy, he, pow_zero, one_mul] at h
  have h' : ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = ((0 : ℤ) : ZMod (p ^ T.n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by rw [Nat.cast_pow]; exact h)
  rw [h', Int.cast_zero]

end Arithmetic2.E.CoreArithmeticNs2322
