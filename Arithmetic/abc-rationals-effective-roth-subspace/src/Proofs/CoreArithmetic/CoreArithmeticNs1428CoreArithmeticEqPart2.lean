import Proofs.CoreArithmetic.CoreArithmeticNs1428CoreArithmeticEqPart3
import Proofs.CombinatoricsGraph.CoreArithmeticNs1428CombinatoricsGraphIff
import Proofs.CombinatoricsGraph.CoreArithmeticNs1428CardAbsLe
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticLe

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1428
open PlacedTensorLiouville Arithmetic2
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

section CMFieldProperties

variable {α β : Type}

private theorem core_arithmetic_eq_lem_17602 (g : α → β) (x y : ArtinGaloisJoinNs α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

private theorem core_arithmetic_eq_lem_4292 (g : α → β) (x y : ArtinGaloisJoinNs α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

private theorem core_arithmetic_eq_lem_23944 (g : α → β) (a : α) : (ArtinGaloisJoinNs.atom a).map g = ArtinGaloisJoinNs.atom (g a) := rfl

private theorem core_arithmetic_eq_lem_13098 (g : α → β) (x₀ : ArtinGaloisJoinNs α) (l : List (ArtinGaloisJoinNs α)) :
    (ArtinGaloisJoinNs.coreArithmeticDef_104 x₀ l).map g = ArtinGaloisJoinNs.coreArithmeticDef_104 (x₀.map g) (l.map (ArtinGaloisJoinNs.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (ArtinGaloisJoinNs.inf (y.map g)) ih

private theorem core_arithmetic_eq_lem_7822 (g : α → β) (x₀ : ArtinGaloisJoinNs α) (l : List (ArtinGaloisJoinNs α)) :
    (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l).map g = ArtinGaloisJoinNs.coreArithmeticDef_30 (x₀.map g) (l.map (ArtinGaloisJoinNs.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (ArtinGaloisJoinNs.sup (y.map g)) ih

private theorem core_arithmetic_eq_lem_12908 {γ : Type} (g : α → ArtinGaloisJoinNs β) (h : β → γ) (x : ArtinGaloisJoinNs α) :
    (x.polynomial_rings_eq_lem_4 g).map h = x.polynomial_rings_eq_lem_4 fun a => (g a).map h :=
  ArtinGaloisJoinNs.abs_eq_lem_692 _ _ _

end CMFieldProperties

section CoreArithmeticNs3364

variable {ι : Type} {dep : ι → ℕ} (s : CoreArithmeticNs3364) {V V' : Type} [Zero V] [Zero V'] (f : V → V')
  (hf : f 0 = 0)
include hf

private theorem core_arithmetic_eq_lem_19796 (a : G.CoreArithmeticModNs dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.CoreArithmeticModNs dep V') := by
  unfold G.CoreArithmeticModNs.map
  rw [ha, hf]

variable [Fintype ι] [DecidableEq ι]

private theorem core_arithmetic_eq_lem_1984 :
    (G.CoreArithmeticNs3364.M dep s (V := V)).map (G.CoreArithmeticModNs.map f) = G.CoreArithmeticNs3364.M dep s (V := V') := by
  have h_log_le_hyp_288 : ∀ b, (G.CoreArithmeticNs3364.coreArithmeticDef_504 dep s b : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep V)).map (G.CoreArithmeticModNs.map f) =
      G.CoreArithmeticNs3364.coreArithmeticDef_504 dep s b := fun b =>
    congrArg₂ ArtinGaloisJoinNs.inf (congrArg ArtinGaloisJoinNs.atom (core_arithmetic_eq_lem_19796 f hf _ rfl))
      (congrArg ArtinGaloisJoinNs.atom (core_arithmetic_eq_lem_19796 f hf _ rfl))
  unfold G.CoreArithmeticNs3364.M
  generalize (Finset.univ : Finset (G.WittSubspaceNs122 dep)).toList = L
  cases L with
  | nil => exact congrArg ArtinGaloisJoinNs.atom (core_arithmetic_eq_lem_19796 f hf _ rfl)
  | cons b l =>
    rw [core_arithmetic_eq_lem_13098, h_log_le_hyp_288, List.map_map,
      show ArtinGaloisJoinNs.map (G.CoreArithmeticModNs.map f) ∘ G.CoreArithmeticNs3364.coreArithmeticDef_504 dep s = G.CoreArithmeticNs3364.coreArithmeticDef_504 dep s from funext h_log_le_hyp_288]

private theorem core_arithmetic_eq_lem_21024 :
    (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := V)).map (G.CoreArithmeticModNs.map f) = G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := V') := by
  unfold G.CoreArithmeticNs3364.CoreArithmeticNs16
  rw [core_arithmetic_eq_lem_17602, core_arithmetic_eq_lem_1984 s f hf, core_arithmetic_eq_lem_7822, List.map_map, core_arithmetic_eq_lem_23944,
    core_arithmetic_eq_lem_19796 f hf _ rfl]
  congr 2
  exact List.map_congr_left fun b _ => congrArg ArtinGaloisJoinNs.atom (core_arithmetic_eq_lem_19796 f hf _ rfl)

private theorem core_arithmetic_eq_lem_20360 {W : Type} (g : W → V) (a : Arithmetic2.CoreArithmeticNs2806 ι W) :
    (G.CoreArithmeticNs3364.S dep s (G.absDef_576 g a)).map (G.CoreArithmeticModNs.map f) = G.CoreArithmeticNs3364.S dep s (G.absDef_576 (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.absDef_576, G.CoreArithmeticNs3364.S]
    rw [core_arithmetic_eq_lem_4292, core_arithmetic_eq_lem_17602, core_arithmetic_eq_lem_1984 s f hf, core_arithmetic_eq_lem_21024 s f hf, core_arithmetic_eq_lem_23944]
    rfl
  | c ω γ =>
    simp only [G.absDef_576, G.CoreArithmeticNs3364.S]
    rw [core_arithmetic_eq_lem_4292, core_arithmetic_eq_lem_17602, core_arithmetic_eq_lem_1984 s f hf, core_arithmetic_eq_lem_21024 s f hf, core_arithmetic_eq_lem_23944,
      core_arithmetic_eq_lem_19796 f hf _ rfl]
    rfl

end CoreArithmeticNs3364

theorem zmod_eq_of_prime_lem_40 (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : MatrixLinearNs370.primeZmodDef_40 p) (ζ : Heights.SchemesCurvesNs758 W T.n) (σ : ℝ)
    (E : G.MatrixLinearNs1586 T.dep → MatrixLinearNs370.towerBound → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) (b : Bool) (x : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806
        T.ι T.V)) :
    G.zmodDef_250 s ζ E σ y' x =
      ((coreArithmeticDef_440 T s b x).map
        (G.CoreArithmeticModNs.map
            fun v : CoreArithmeticStruct68 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval
        (G.primeZmodDef_38 ζ E σ) := by
  unfold G.zmodDef_250 coreArithmeticDef_440
  rw [core_arithmetic_eq_lem_12908]
  refine congrArg (ArtinGaloisJoinNs.eval _) (congrArg (fun F => ArtinGaloisJoinNs.polynomial_rings_eq_lem_4 F x) (funext fun a => ?_))
  exact (core_arithmetic_eq_lem_20360 s (fun v : CoreArithmeticStruct68 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))
    (funext hy') (fun v => ((v, b) : CoreArithmeticStruct68 T)) a).symm

theorem core_arithmetic_eq_zero_lem_798 (T : Arithmetic2.WittSubspaceNs848) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ)
    (e : T.V → T.ι → ℕ) (p : ℕ) (y' : T.V → T.ι → ℤ) (hT : T.MatrixLinearNs126) (hV :
        Arithmetic2.E.CoprimeLogStruct T Q J q y e)
    (hy' : ∀ v, Arithmetic2.E.IsPolynomialRingsEqPred136 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) (l : T.ι) :
    ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0 := by
  have h := hy' T.o l
  rw [hV.zero, hV.small T.o hT.zero] at h
  simp only [Pi.zero_apply, pow_zero, one_mul] at h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  exact Int.modEq_zero_iff_dvd.1 h

private theorem prime_zmod_le_lem_8 : IsCoreArithmeticLePred144 :=
  core_arithmetic_mem_lem_170 combinatorics_graph_eq_lem_2372 combinatorics_graph_le_lem_2262 combinatorics_graph_eq_lem_1274 combinatorics_graph_eq_lem_2786
    core_arithmetic_le_lem_2202

private theorem CoreArithmeticNs910.core_arithmetic_prop_of_prime_zmod_lem_4 {T : Arithmetic2.WittSubspaceNs848} {s : CoreArithmeticNs3364} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : CoreArithmeticNs910 T s m dp w ε) (h : CoreArithmeticNs400 T s m)
    (hε : 0 ≤ ε) (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p}
    (ζ : Heights.SchemesCurvesNs758 W T.n) (σ : ℝ) (E : G.MatrixLinearNs1586 T.dep → MatrixLinearNs370.towerBound → ZMod (p ^
        T.n))
    (y' : T.V → T.ι → ℤ) (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h_step_hyp_26672 : L.IsPrimeNormPrimeIffPred T (coreArithmeticDef_1182 T s) ζ σ E
        (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V)) (h₁ : coreArithmeticDef_440 T s b u ∈ coreArithmeticDef_1182 T s)
    (h₂ : coreArithmeticDef_440 T s b u ⊓ coreArithmeticDef_440 T s b' u' ∈ coreArithmeticDef_1182 T s) :
    |ConvexMeasureNs2062.rel (L.wittSubspaceDef_966 T b u) (L.wittSubspaceDef_966 T b' u') -
        ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' u) (G.zmodDef_250 s ζ E σ y' u')| ≤ 2 * (w * ε) := by
  have log_height_finrank_log_le_lem_8 : ∀ x ∈ coreArithmeticDef_1182 T s, (absDef_456 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ((prime_zmod_le_lem_8 T s m h).1 x hx).2.trans hw)
      hε
  rw [zmod_eq_of_prime_lem_40 T s p W ζ σ E y' hy' b u,
    zmod_eq_of_prime_lem_40 T s p W ζ σ E y' hy' b' u', two_mul]
  exact abs_le_lem_978 _ _ _ _ _ _ ((h_step_hyp_26672 _ h₁).trans (log_height_finrank_log_le_lem_8 _ h₁)) ((h_step_hyp_26672 _ h₂).trans (log_height_finrank_log_le_lem_8 _ h₂))

theorem CoreArithmeticNs910.core_arithmetic_prop_of_prime_zmod_lem_6 {T : Arithmetic2.WittSubspaceNs848} {s : CoreArithmeticNs3364} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : CoreArithmeticNs910 T s m dp w ε) (h : CoreArithmeticNs400 T s m)
    (hε : 0 ≤ ε) (hw : 35 * m ^ 3 ≤ w) (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p)
    (ζ : Heights.SchemesCurvesNs758 W T.n) (σ : ℝ) (E : G.MatrixLinearNs1586 T.dep → MatrixLinearNs370.towerBound → ZMod (p ^
        T.n))
    (y' : T.V → T.ι → ℤ) (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h_step_hyp_26672 : L.IsPrimeNormPrimeIffPred T (coreArithmeticDef_1182 T s) ζ σ E
        (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (r : Arithmetic2.WittSubspaceNs74 T.ι T.V) (hr : r ∈ T.rules) :
    |ConvexMeasureNs2062.rel (L.wittSubspaceDef_966 T true r.S) (L.wittSubspaceDef_966 T false (r.K T.o)) -
        ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε)
            ∧
      ∀ f ∈ r.pl, |ConvexMeasureNs2062.rel (L.wittSubspaceDef_966 T true r.S) (L.wittSubspaceDef_966 T false f.P) -
          ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
        |ConvexMeasureNs2062.rel (L.wittSubspaceDef_966 T true r.S) (L.wittSubspaceDef_966 T true (.atom (.t r.z {f.ϖ} r.θ))) -
          ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤
          2 * (w * ε) := by
  have hmem := (prime_zmod_le_lem_8 T s m h).2.2 r hr
  have key := L.core_arithmetic_prop_of_prime_zmod_lem_4 h hε hw ζ σ E y' hy' h_step_hyp_26672
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩

end ExplicitBounds.CoreArithmeticNs1428
