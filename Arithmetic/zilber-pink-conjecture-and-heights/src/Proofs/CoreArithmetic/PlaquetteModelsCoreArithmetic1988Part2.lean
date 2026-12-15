module
public import Proofs.CombinatoricsGraph.PlaquetteModelsArtinGaloisNs846
public import Proofs.CombinatoricsGraph.PlaquetteModelsCoreArithmeticNs2528
public import Proofs.CoreArithmetic.PlaquetteModelsCombinatoricsGraphNs838Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

namespace CoreArithmeticNs3426
variable {𝓛 : CoreArithmeticNs1872} {MatrixLinearNs1324 coreArithmeticDef_830 CombinatoricsGraphNs618 ι κ : Type}

def coreArithmeticDef_1988 (z : Option 𝓛.MatrixLinearNs1586) : Option 𝓛.WittSubspaceNs754 → F := z.elim 0 fun n k => k.elim 1 (𝓛.tensorLiouvilleDef_16 n)
def injDef_126 (z : Option (Fin (𝓛.H + 1))) : Option (Fin 𝓛.b) → F := z.elim 0 fun c k => k.elim 1 (normDef_18 𝓛.b c)

private lemma inj_eq_lem_532 {A K : Type} {e : A → K → F} (he : e.Injective) :
    (fun o : Option A => o.elim 0 fun t (k : Option K) => k.elim 1 (e t)).Injective := by
  intro o o' h
  have h0 := congrFun h none
  cases o <;> cases o' <;> simp at h0 ⊢
  exact he (funext fun k => by simpa using congrFun h (some k))

lemma abs_lt_lem_328 : (𝓛.tensorLiouvilleDef_16).Injective := fun _ _ h =>
  Prod.ext (funext fun k => congrFun h (.inl k)) (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma inj_abs_eq_lem_12 : (coreArithmeticDef_1988 (𝓛 := 𝓛)).Injective := inj_eq_lem_532 abs_lt_lem_328

def coreArithmeticDef_2254 (ν : MatrixLinearNs1324 ≃ ArtinGaloisNs846 𝓛) : Option MatrixLinearNs1324 ↪ (Bool ⊕ 𝓛.WittSubspaceNs754 → F) where
  toFun o k := k.elim (fun b => cond b (coreArithmeticDef_1988 (o.map fun o => coreArithmeticDef_824 (ν o)) none) (IsCoreArithmeticExistsPred134 ν o))
    fun k => coreArithmeticDef_1988 (o.map fun o => coreArithmeticDef_824 (ν o)) (some k)
  inj' o o' h := Option.map_injective (inj_abs_lt_lem_16.comp ν.injective) (inj_abs_eq_lem_12 (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma abs_exists_lem_458 (ν : MatrixLinearNs1324 ≃ ArtinGaloisNs846 𝓛) : coreArithmeticDef_2254 ν none = 0 := by
  funext k
  rcases k with (_ | _) | _ <;> simp [coreArithmeticDef_2254, coreArithmeticDef_1988, IsCoreArithmeticExistsPred134]

lemma core_arithmetic_eq_zero_lem_1052 [Fintype coreArithmeticDef_830] [Fintype CombinatoricsGraphNs618] (h : card coreArithmeticDef_830 ≤ 2 ^ card CombinatoricsGraphNs618) :
    ∃ mvpolyPolyDef_574 : Option coreArithmeticDef_830 ↪ (Option CombinatoricsGraphNs618 → F), mvpolyPolyDef_574 none = 0 ∧ ∀ t, mvpolyPolyDef_574 (some t) none = 1 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := coreArithmeticDef_830) (β := CombinatoricsGraphNs618 → F) (by simpa using h)
  exact ⟨⟨_, inj_eq_lem_532 e.injective⟩, rfl, fun _ => rfl⟩

def coreArithmeticDef_2358 {sumDef_210 : Type} (artinGaloisDef_1328 : Option MatrixLinearNs1324 → sumDef_210 → F) (mvpolyPolyDef_574 : Option coreArithmeticDef_830 → CombinatoricsGraphNs618 → F) (z : Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) :
    sumDef_210 ⊕ CombinatoricsGraphNs618 ⊕ Unit → F :=
  Sum.elim (artinGaloisDef_1328 (z.bind Sum.getLeft?)) (Sum.elim (mvpolyPolyDef_574 ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    propIndicator ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma inj_prop_lem_214 {sumDef_210 : Type} (artinGaloisDef_1328 : Option MatrixLinearNs1324 ↪ (sumDef_210 → F)) (mvpolyPolyDef_574 : Option coreArithmeticDef_830 ↪ (CombinatoricsGraphNs618 → F)) :
    (coreArithmeticDef_2358 artinGaloisDef_1328 mvpolyPolyDef_574).Injective := by
  intro z z' h
  have h1 := artinGaloisDef_1328.injective (funext fun k => congrFun h (.inl k))
  have h2 := mvpolyPolyDef_574.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  rcases z with _ | _ | ⟨t, b⟩ <;> rcases z' with _ | _ | ⟨t', b'⟩ <;> simp_all [coreArithmeticDef_2358, tensor_liouville_eq_lem_104]
  cases b <;> cases b' <;> simp_all

def coreArithmeticDef_1758 (tg : 𝓛.coreArithmeticDef_770 → 𝓛.PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) (i : MatrixLinearProductsNs 𝓛) : Option coreArithmeticDef_830 :=
  (core_arithmetic_eq_lem_62 (fun s : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma core_arithmetic_prop_of_abs_lem_16 [Fintype coreArithmeticDef_830] {artin_galois_le_lem_820 : 𝓛.coreArithmeticDef_770 → 𝓛.CoreArithmeticNs428 → F} {tg : 𝓛.coreArithmeticDef_770 → 𝓛.PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)}
    {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494} {v : (MatrixLinearNs1324 → ArtinGaloisJoinNs (𝓛.l + 1)) → ConvexMeasureNs1494} (hw : IsCoreArithmeticPropPred32 E artin_galois_le_lem_820 tg v)
    (h : #{s : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.ArtinGaloisNs2632 * 2 ^ 𝓛.T) :
    CoreArithmeticStruct350 tg (coreArithmeticDef_1758 tg) := by
  have key : ∀ i t, coreArithmeticDef_1758 tg i = some t ↔ ∃ p : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906, tg p.1 p.2 = some (.inr (t, true)) ∧
      artinGaloisDef_56 (fun s : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) p =
        Fintype.equivFin _ i := by
    intro i t
    simp only [coreArithmeticDef_1758, Option.bind_eq_some_iff, core_arithmetic_iff_lem_410]
    constructor
    · rintro ⟨p, ⟨hS, hr⟩, hp⟩
      refine ⟨p, ?_, hr⟩
      rcases e : tg p.1 p.2 with _ | _ | ⟨t', b⟩ <;> simp_all
    · rintro ⟨p, hp, hr⟩
      exact ⟨p, ⟨by simp [hp], hr⟩, by simp [hp]⟩
  refine ⟨fun i i' t h h' => ?_, fun t => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨j, s, hs⟩ => ?_⟩⟩
  · obtain ⟨p, hp, hr⟩ := (key i t).1 h
    obtain ⟨p', hp', hr'⟩ := (key i' t).1 h'
    obtain ⟨e1, e2⟩ := abs_iff_lem_6 hw hp hp'
    obtain rfl : p = p' := Prod.ext e1 e2
    exact (Fintype.equivFin _).injective (Fin.ext (hr.symm.trans hr'))
  · obtain ⟨p, hp, -⟩ := (key i t).1 hi
    exact ⟨p.1, p.2, hp⟩
  · have hS : (fun s : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) (j, s) := by
      simp [hs]
    have hc : #{p : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 | ((tg p.1 p.2).bind Sum.getRight?).map Prod.snd = some true} ≤
        card (MatrixLinearProductsNs 𝓛) := by
      refine le_trans (card_le_card fun p => ?_) (h.trans ?_)
      · simp only [mem_filter, mem_univ, true_and]
        rcases tg p.1 p.2 with _ | _ | ⟨t', b⟩ <;> simp
      · simp [MatrixLinearProductsNs, mul_comm]
    exact ⟨(Fintype.equivFin _).symm ⟨_, (abs_lt_lem_484 (S := fun s : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 =>
      ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) hS).trans_le (by convert hc)⟩,
      (key _ t).2 ⟨(j, s), hs, by rw [Equiv.apply_symm_apply]⟩⟩

variable [Fintype coreArithmeticDef_830] [Fintype CombinatoricsGraphNs618] {ν : MatrixLinearNs1324 ≃ ArtinGaloisNs846 𝓛} {mvpolyPolyDef_574 : Option coreArithmeticDef_830 ↪ (Option CombinatoricsGraphNs618 → F)} {ArtinGaloisNs636 : (ι → F) → Prop}
  {artin_galois_le_lem_820 : (ι → F) → 𝓛.coreArithmeticDef_770 → 𝓛.CoreArithmeticNs428 → F} {tg : (ι → F) → 𝓛.coreArithmeticDef_770 → 𝓛.PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)}
  {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494} {v : (ι → F) → (MatrixLinearNs1324 → ArtinGaloisJoinNs (𝓛.l + 1)) → ConvexMeasureNs1494} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {coreArithmeticDef_680 : (ι → F) → MatrixLinearProductsNs 𝓛 → Option coreArithmeticDef_830}

lemma core_arithmetic_eq_lem_10688 (h : CoreArithmeticNs2528 ArtinGaloisNs636 s a) (c0 : mvpolyPolyDef_574 none = 0) (rk : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 → (Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ Option CombinatoricsGraphNs618 ⊕ Unit → κ)
    (hk : ∀ x, ArtinGaloisNs636 x → ∀ p k, a x (rk p k) = coreArithmeticDef_2358 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574 (tg x p.1 p.2) k)
    (h1 : card (𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) + card (MatrixLinearProductsNs 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card CombinatoricsGraphNs618 + σ + 10 ^ 5 ≤ q) :
    CoreArithmeticNs2528 ArtinGaloisNs636 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (MatrixLinearProductsNs 𝓛)) × Option CombinatoricsGraphNs618 =>
      mvpolyPolyDef_574 (coreArithmeticDef_1758 (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  refine h.core_arithmetic_eq_lem_22220 ((CoreArithmeticNs2252.convexMeasureDef_48 (n := card (MatrixLinearProductsNs 𝓛)) (h1.trans h2) (fun j => rk j (.inr (.inr ())))
    fun j k => rk j (.inr (.inl k))).le (by simp only [Fintype.card_option]; nb) fun _ => rfl) fun x hx => ?_
  funext p
  have hS : (fun j => a x (rk j (.inr (.inr ()))) = 1) =
      fun s : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 => ((tg x s.1 s.2).bind Sum.getRight?).map Prod.snd = some true := by
    funext j
    rw [hk x hx]
    exact core_arithmetic_eq_lem_3558 _
  rw [hS, core_arithmetic_eq_lem_6212]
  simp only [coreArithmeticDef_1758, Equiv.apply_symm_apply, hk x hx]
  cases core_arithmetic_eq_lem_62 (fun s : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 => ((tg x s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) p.1 <;>
    simp [coreArithmeticDef_2358, c0]

variable (hw : ∀ x, ArtinGaloisNs636 x → IsCoreArithmeticPropPred32 E (artin_galois_le_lem_820 x) (tg x) (v x)) (ho : ∀ x, ArtinGaloisNs636 x → CoreArithmeticStruct350 (tg x) (coreArithmeticDef_680 x))
  (c0 : mvpolyPolyDef_574 none = 0) (c1 : ∀ t, mvpolyPolyDef_574 (some t) none = 1) (convexMeasureDef_652 : MatrixLinearProductsNs 𝓛 → Option CombinatoricsGraphNs618 → κ)
  (hr : ∀ x, ArtinGaloisNs636 x → ∀ i k, a x (convexMeasureDef_652 i k) = mvpolyPolyDef_574 (coreArithmeticDef_680 x i) k)
include hw ho c0 c1 hr

lemma core_arithmetic_prop_lem_544 (h : CoreArithmeticNs2528 ArtinGaloisNs636 s a) (k₀ : κ)
    (rk : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 → (Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ Option CombinatoricsGraphNs618 ⊕ Unit → κ)
    (hk : ∀ x, ArtinGaloisNs636 x → ∀ p k, a x (rk p k) = coreArithmeticDef_2358 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574 (tg x p.1 p.2) k)
    (h1 : 2 * (card (𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) + card (MatrixLinearProductsNs 𝓛)) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card CombinatoricsGraphNs618 + 4 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : CoreArithmeticNs2528 ArtinGaloisNs636 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : (𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) × Option 𝓛.WittSubspaceNs754 =>
      coreArithmeticDef_1988 ((coreArithmeticDef_2476 ν (coreArithmeticDef_680 x) (artin_galois_le_lem_820 x) (tg x)).src p.1.1 p.1.2) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine h.tensor_liouville_prop_lem_132 (D := 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 ⊕ MatrixLinearProductsNs 𝓛 × Bool) (fun y j k => y (rk j k))
    (fun y d k => d.elim (fun j => Sum.elim (fun c => y (rk j (.inl c))) (fun _ => 0) k)
      fun i => Sum.elim (fun _ => 0) (Sum.elim (fun w => y (convexMeasureDef_652 i.1 w)) fun _ => cond i.2 (y (convexMeasureDef_652 i.1 none)) 0) k)
    (fun y d k => d.elim (fun j => y (rk j (.inl (k.elim (.inl true) .inr))))
      fun i => y (convexMeasureDef_652 i.1 none) * coreArithmeticDef_1988 (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun j k => LinearRecurrenceNs152.polynomialRingsDef_42 _) ?_ ?_ (inj_prop_lem_214 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574) (fun x z k => coreArithmeticDef_1988 (z.bind (IsCoreArithmeticExistsPred320 ν (coreArithmeticDef_680 x))) k)
    (fun x j => tg x j.1 j.2)
    (fun x d => d.elim (fun j => ((tg x j.1 j.2).bind Sum.getLeft?).map .inl)
      fun i => (coreArithmeticDef_680 x i.1).map fun t => .inr (t, i.2))
    (fun x hx j => funext (hk x hx j)) ?_ ?_ ?_ h2 ?_ h4 (by omega)
  · rintro (j | ⟨i, b⟩) (c | w | u)
    all_goals first | exact LinearRecurrenceNs152.polynomialRingsDef_42 _ | exact LinearRecurrenceNs152.const _ | exact (LinearRecurrenceNs152.polynomialRingsDef_42 (convexMeasureDef_652 i none)).map fun v => cond b v 0
  · rintro (j | ⟨i, b⟩) k
    exacts [LinearRecurrenceNs152.polynomialRingsDef_42 _, (LinearRecurrenceNs152.polynomialRingsDef_42 _).map (· * _)]
  · rintro x hx (j | ⟨i, b⟩)
    · rcases e : tg x j.1 j.2 with _ | o | ⟨t, b⟩ <;> constructor <;> funext k <;>
        rcases k with (_ | _) | _ | _ <;> simp [coreArithmeticDef_2358, hk x hx, e, c0, coreArithmeticDef_2254, coreArithmeticDef_1988, core_arithmetic_eq_lem_20766 (ho x hx)]
    · rcases e : coreArithmeticDef_680 x i with _ | t
      · constructor <;> funext k <;> rcases k with (_ | _) | _ | _ <;>
          simp [coreArithmeticDef_2358, hr x hx, e, c0, coreArithmeticDef_1988, abs_exists_lem_458]
      · constructor <;> funext k <;> rcases k with (_ | _) | _ | _ <;>
          simp [coreArithmeticDef_2358, hr x hx, e, c1, abs_exists_lem_458, core_arithmetic_eq_lem_22644 (ho x hx) e, tensor_liouville_eq_lem_104]
  · intro x hx j
    rcases e : tg x j.1 j.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl j, by simp [e]⟩
    · exact ⟨.inl j, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (core_arithmetic_iff_lem_242 (ho x hx) (hw x hx) t b).2 ⟨j.1, j.2, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at h1 ⊢
    omega
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_bool, Fintype.card_fin, Fintype.card_unit]
    omega

lemma core_arithmetic_eq_lem_25264 (h : CoreArithmeticNs2528 ArtinGaloisNs636 s a) (k₀ : κ) (matrixLinearDef_666 : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 → Option 𝓛.WittSubspaceNs754 → κ)
    (hs : ∀ x, ArtinGaloisNs636 x → ∀ p k, a x (matrixLinearDef_666 p k) = coreArithmeticDef_1988 ((coreArithmeticDef_2476 ν (coreArithmeticDef_680 x) (artin_galois_le_lem_820 x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.MatrixLinearNs1586 + card (𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : CoreArithmeticNs2528 ArtinGaloisNs636 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.MatrixLinearNs1586 × Option (Fin 𝓛.b) =>
      injDef_126 ((coreArithmeticDef_2476 ν (coreArithmeticDef_680 x) (artin_galois_le_lem_820 x) (tg x)).IsCoreArithmeticExistsPred54 p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.tensor_liouville_prop_lem_132 (Q := 𝓛.MatrixLinearNs1586) (D := Option (𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906))
    (fun y n k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (convexMeasureDef_652 (n.1, r.1) none)) fun _ => 1) * coreArithmeticDef_1988 (some n) k)
    (fun y d k => d.elim 0 fun p => y (matrixLinearDef_666 p k)) (fun y d k => d.elim 0 fun p => y (matrixLinearDef_666 p none) * injDef_126 (some p.1.2.1) k)
    ?_ ?_ ?_ inj_abs_eq_lem_12 (fun x z k => injDef_126 (z.bind (coreArithmeticDef_2476 ν (coreArithmeticDef_680 x) (artin_galois_le_lem_820 x) (tg x)).IsCoreArithmeticExistsPred54) k)
    (fun x n => if coreArithmeticDef_64 ν (coreArithmeticDef_680 x) n = none then none else some n)
    (fun x d => d.bind fun p => (coreArithmeticDef_2476 ν (coreArithmeticDef_680 x) (artin_galois_le_lem_820 x) (tg x)).src p.1 p.2) ?_ ?_ ?_ ?_ h2 ?_ h4
    (by omega)).le le_rfl ?_
  · rintro ⟨g, q | ⟨r, b⟩ | c⟩ k
    all_goals first | exact LinearRecurrenceNs152.const _ | exact (LinearRecurrenceNs152.polynomialRingsDef_42 (convexMeasureDef_652 (g, r) none)).map (· * _)
  · rintro (_ | p) k
    exacts [LinearRecurrenceNs152.const _, LinearRecurrenceNs152.polynomialRingsDef_42 _]
  · rintro (_ | p) k
    exacts [LinearRecurrenceNs152.const _, (LinearRecurrenceNs152.polynomialRingsDef_42 (matrixLinearDef_666 p none)).map (· * _)]
  · rintro x hx ⟨g, q | ⟨r, b⟩ | c⟩
    · simp [coreArithmeticDef_64]
    · funext k
      rcases e : coreArithmeticDef_680 x (g, r) with _ | t <;> simp [coreArithmeticDef_64, hr x hx, e, c0, c1, coreArithmeticDef_1988]
    · simp [coreArithmeticDef_64]
  · rintro x hx (_ | p)
    · constructor <;> funext k <;> simp [coreArithmeticDef_1988, injDef_126]
    · refine ⟨funext (hs x hx p), funext fun k => ?_⟩
      rcases e : (coreArithmeticDef_2476 ν (coreArithmeticDef_680 x) (artin_galois_le_lem_820 x) (tg x)).src p.1 p.2 with _ | n
      · simp [hs x hx, e, coreArithmeticDef_1988, injDef_126]
      · simp [hs x hx, e, coreArithmeticDef_1988, injDef_126, core_arithmetic_eq_lem_12696 (ho x hx) (hw x hx) e]
  · intro x hx n
    by_cases hn : coreArithmeticDef_64 ν (coreArithmeticDef_680 x) n = none
    · exact ⟨none, by simp [hn]⟩
    · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hn
      obtain ⟨j, s, hj⟩ := abs_exists_lem_56 (ho x hx) (hw x hx) hz
      exact ⟨some (j, s), by simp [hn, (core_arithmetic_iff_lem_624 (ho x hx)).2 ⟨z, hj, hz⟩]⟩
  · simp only [Fintype.card_option]
    omega
  · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  · intro x hx
    funext p
    rcases p with k | ⟨n, k⟩
    · rfl
    · by_cases hn : coreArithmeticDef_64 ν (coreArithmeticDef_680 x) n = none
      · simp [hn, (abs_iff_lem_4 (ho x hx) (hw x hx)).2 hn]
      · simp [hn]

omit ho convexMeasureDef_652 hr in
theorem control (hF : CoreArithmeticNs2252 s fun x => coreArithmeticDef_614 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574 (artin_galois_le_lem_820 x) (tg x))
    (hc : ∀ x, ArtinGaloisNs636 x → #{p : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.ArtinGaloisNs2632 * 2 ^ 𝓛.T)
    (h1 : CombinatoricsGraphNs838 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card CombinatoricsGraphNs618 + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    CoreArithmeticNs2528 ArtinGaloisNs636 (s + N * q ^ 100) fun x (y : BitHypercube 𝓛.T × Option _) =>
      y.2.elim 1 ((coreArithmeticDef_2476 ν (coreArithmeticDef_1758 (tg x)) (artin_galois_le_lem_820 x) (tg x)).coreArithmeticDef_102 y.1) := by
  have hs := h1.core_arithmetic_le_lem_12
  have hn := h1.core_arithmetic_le_lem_6
  have ho : ∀ x, ArtinGaloisNs636 x → CoreArithmeticStruct350 (tg x) (coreArithmeticDef_1758 (tg x)) := fun x hx => core_arithmetic_prop_of_abs_lem_16 (hw x hx) (hc x hx)
  have h0 := hF.on.core_arithmetic_eq_lem_22220 (ArtinGaloisNs636 := ArtinGaloisNs636) (CoreArithmeticNs2252.core_arithmetic_eq_lem_1902 (Empty.elim : Empty → _) fun _ => (1 : F))
    (g := fun _ (_ : Unit) => 1) fun _ _ => rfl
  have hA := core_arithmetic_eq_lem_10688 (ν := ν) (N := 3 * N) (q := q) (σ := σ) h0 c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have hB := core_arithmetic_prop_lem_544 (N := 3 * N) (q := q) (σ := σ) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) hA (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have hC := core_arithmetic_eq_lem_25264 (N := 3 * N) (q := q) (σ := σ) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) hB (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (hC.proj fun y => y.2.elim (.inl (.inl (.inl (.inr ())))) fun k => k.elim
    (fun k => k.2.elim (fun l => .inl (.inl (.inl (.inl ((y.1, k.1), .inl l)))))
      fun z => .inl (.inr (((y.1, k.1), z.1), z.2)))
    fun k => .inr ((y.1, k.1), k.2)).le (h1.matrix_linear_eq_lem_60 (by omega)) fun x _ => ?_
  funext ⟨g, o⟩
  rcases o with _ | ⟨⟨c, w⟩, l | ⟨sl, matrix_linear_eq_zero_lem_412⟩⟩ | ⟨u, coreArithmeticDef_352⟩ <;> try rfl
  · rcases e : (coreArithmeticDef_2476 ν (coreArithmeticDef_1758 (tg x)) (artin_galois_le_lem_820 x) (tg x)).src (g, c, w) sl with _ | n <;>
      simp [WittSubspaceNs422.coreArithmeticDef_102, coreArithmeticDef_1988, e]
  · rcases e : (coreArithmeticDef_2476 ν (coreArithmeticDef_1758 (tg x)) (artin_galois_le_lem_820 x) (tg x)).IsCoreArithmeticExistsPred54 (g, u) with _ | n <;> simp [WittSubspaceNs422.coreArithmeticDef_102, injDef_126, e]

end CoreArithmeticNs3426
end
end PlacedTensorLiouville.PlaquetteModels
