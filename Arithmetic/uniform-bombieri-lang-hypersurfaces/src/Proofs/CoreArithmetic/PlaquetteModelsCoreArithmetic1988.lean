module

public import Proofs.CoreArithmetic.PlaquetteModelsArtinGaloisNs846
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs2528
public import Proofs.CoreArithmetic.PlaquetteModelsCombinatoricsGraphNs838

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

lemma abs_lt_lem_328 : (𝓛.tensorLiouvilleDef_16).Injective := fun _ _ h => Prod.ext (funext fun k => congrFun h (.inl k))
  (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma inj_abs_eq_lem_12 : (coreArithmeticDef_1988 (𝓛 := 𝓛)).Injective := by
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (abs_lt_lem_328 (funext fun k => congrFun h (some k)))

def coreArithmeticDef_2254 (ν : MatrixLinearNs1324 ≃ ArtinGaloisNs846 𝓛) : Option MatrixLinearNs1324 ↪ (Bool ⊕ 𝓛.WittSubspaceNs754 → F) where
  toFun o k := k.elim (fun b => cond b (coreArithmeticDef_1988 (o.map fun o => coreArithmeticDef_824 (ν o)) none) (IsCoreArithmeticExistsPred134 ν o))
    fun k => coreArithmeticDef_1988 (o.map fun o => coreArithmeticDef_824 (ν o)) (some k)
  inj' o o' h := Option.map_injective (inj_abs_lt_lem_16.comp ν.injective) (inj_abs_eq_lem_12 (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma abs_exists_lem_458 (ν : MatrixLinearNs1324 ≃ ArtinGaloisNs846 𝓛) : coreArithmeticDef_2254 ν none = 0 := by
  funext k; rcases k with (_ | _) | k
  exacts [core_arithmetic_eq_zero_lem_742 (by simp), rfl, rfl]

lemma core_arithmetic_eq_zero_lem_1052 [Fintype coreArithmeticDef_830] [Fintype CombinatoricsGraphNs618] (h : card coreArithmeticDef_830 ≤ 2 ^ card CombinatoricsGraphNs618) :
    ∃ mvpolyPolyDef_574 : Option coreArithmeticDef_830 ↪ (Option CombinatoricsGraphNs618 → F), mvpolyPolyDef_574 none = 0 ∧ ∀ t, mvpolyPolyDef_574 (some t) none = 1 := by
  obtain ⟨e⟩ : Nonempty (coreArithmeticDef_830 ↪ (CombinatoricsGraphNs618 → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨⟨fun o => o.elim 0 fun t k => k.elim 1 (e t), ?_⟩, rfl, fun _ => rfl⟩
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (e.injective (funext fun k => congrFun h (some k)))

def coreArithmeticDef_2358 {sumDef_210 : Type} (artinGaloisDef_1328 : Option MatrixLinearNs1324 → sumDef_210 → F) (mvpolyPolyDef_574 : Option coreArithmeticDef_830 → CombinatoricsGraphNs618 → F) (z : Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) :
    sumDef_210 ⊕ CombinatoricsGraphNs618 ⊕ Unit → F :=
  Sum.elim (artinGaloisDef_1328 (z.bind Sum.getLeft?)) (Sum.elim (mvpolyPolyDef_574 ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    propIndicator ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma inj_prop_lem_214 {sumDef_210 : Type} (artinGaloisDef_1328 : Option MatrixLinearNs1324 ↪ (sumDef_210 → F)) (mvpolyPolyDef_574 : Option coreArithmeticDef_830 ↪ (CombinatoricsGraphNs618 → F)) :
    (coreArithmeticDef_2358 artinGaloisDef_1328 mvpolyPolyDef_574).Injective := fun z z' h => by
  have h1 := artinGaloisDef_1328.injective (funext fun k => congrFun h (.inl k))
  have h2 := mvpolyPolyDef_574.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  simp only [coreArithmeticDef_2358, Sum.elim_inr, core_arithmetic_iff_lem_458, core_arithmetic_iff_lem_890] at h3
  rcases z with _ | o | ⟨t, _ | _⟩ <;> rcases z' with _ | o' | ⟨t', _ | _⟩ <;> simp_all

def coreArithmeticDef_1758 (tg : 𝓛.coreArithmeticDef_770 → 𝓛.PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) (i : MatrixLinearProductsNs 𝓛) : Option coreArithmeticDef_830 :=
  (core_arithmetic_eq_lem_62 (fun s : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma core_arithmetic_prop_of_abs_lem_16 [Fintype coreArithmeticDef_830] {artin_galois_le_lem_820 : 𝓛.coreArithmeticDef_770 → 𝓛.CoreArithmeticNs428 → F} {tg : 𝓛.coreArithmeticDef_770 → 𝓛.PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)}
    {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494} {v : (MatrixLinearNs1324 → ArtinGaloisJoinNs (𝓛.l + 1)) → ConvexMeasureNs1494} (hw : IsCoreArithmeticPropPred32 E artin_galois_le_lem_820 tg v)
    (h : #{s : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.ArtinGaloisNs2632 * 2 ^ 𝓛.T) :
    CoreArithmeticStruct350 tg (coreArithmeticDef_1758 tg) := by
  let S := fun s : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true
  have k : ∀ i t, coreArithmeticDef_1758 tg i = some t ↔
      ∃ s : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906, tg s.1 s.2 = some (.inr (t, true)) ∧ artinGaloisDef_56 S s = Fintype.equivFin _ i := fun i t => by
    simp only [coreArithmeticDef_1758, Option.bind_eq_some_iff (f := fun s : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 => Option.map _ _), core_arithmetic_iff_lem_410]
    refine exists_congr fun s => ?_
    rcases tg s.1 s.2 with _ | o | ⟨t', _ | _⟩ <;> simp [S, and_comm]
  refine ⟨fun i i' t a a' => ?_, fun t => ⟨fun ⟨i, a⟩ => let ⟨s, b, _⟩ := (k i t).1 a; ⟨_, _, b⟩, fun ⟨j, s, a⟩ => ?_⟩⟩
  · obtain ⟨s, b, c⟩ := (k i t).1 a
    obtain ⟨s', b', c'⟩ := (k i' t).1 a'
    obtain rfl : s = s' := Prod.ext (abs_iff_lem_6 hw b b').1 (abs_iff_lem_6 hw b b').2
    exact (Fintype.equivFin _).injective (Fin.ext (c.symm.trans c'))
  · have : artinGaloisDef_56 S (j, s) < card (MatrixLinearProductsNs 𝓛) := by
      refine (abs_lt_lem_484 (by simp [S, a])).trans_le ((card_le_card fun p => ?_).trans (h.trans_eq (by simp [mul_comm])))
      simp only [mem_filter, mem_univ, true_and, S]
      rcases tg p.1 p.2 with _ | o | t' <;> simp
    exact ⟨(Fintype.equivFin _).symm ⟨_, this⟩, (k _ t).2 ⟨(j, s), a, by simp⟩⟩

variable [Fintype coreArithmeticDef_830] [Fintype CombinatoricsGraphNs618] {ν : MatrixLinearNs1324 ≃ ArtinGaloisNs846 𝓛} {mvpolyPolyDef_574 : Option coreArithmeticDef_830 ↪ (Option CombinatoricsGraphNs618 → F)} {ArtinGaloisNs636 : (ι → F) → Prop}
  {artin_galois_le_lem_820 : (ι → F) → 𝓛.coreArithmeticDef_770 → 𝓛.CoreArithmeticNs428 → F} {tg : (ι → F) → 𝓛.coreArithmeticDef_770 → 𝓛.PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)}
  {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494} {v : (ι → F) → (MatrixLinearNs1324 → ArtinGaloisJoinNs (𝓛.l + 1)) → ConvexMeasureNs1494} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {coreArithmeticDef_680 : (ι → F) → MatrixLinearProductsNs 𝓛 → Option coreArithmeticDef_830}

lemma core_arithmetic_eq_lem_10688 (h : CoreArithmeticNs2528 ArtinGaloisNs636 s a) (c0 : mvpolyPolyDef_574 none = 0) (rk : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 → (Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ Option CombinatoricsGraphNs618 ⊕ Unit → κ)
    (hk : ∀ x, ArtinGaloisNs636 x → ∀ p k, a x (rk p k) = coreArithmeticDef_2358 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574 (tg x p.1 p.2) k)
    (h1 : card (𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) + card (MatrixLinearProductsNs 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card CombinatoricsGraphNs618 + σ + 10 ^ 5 ≤ q) :
    CoreArithmeticNs2528 ArtinGaloisNs636 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (MatrixLinearProductsNs 𝓛)) × Option CombinatoricsGraphNs618 =>
      mvpolyPolyDef_574 (coreArithmeticDef_1758 (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  refine (h.core_arithmetic_eq_lem_22220 (CoreArithmeticNs2252.convexMeasureDef_48 (J := 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) (h1.trans h2) (fun p => rk p (.inr (.inr ())))
    fun p (k : Option CombinatoricsGraphNs618) => rk p (.inr (.inl k)))
    fun x hx => funext fun p => ?_).le ?_ fun _ _ => rfl
  · simp only [hk x hx, coreArithmeticDef_2358, Sum.elim_inr, Sum.elim_inl, core_arithmetic_eq_lem_3558, core_arithmetic_eq_lem_6212, coreArithmeticDef_1758, Equiv.apply_symm_apply]
    cases core_arithmetic_eq_lem_62 (J := 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) _ p.1.1 <;> simp [c0]
  · calc _ ≤ s + q * N * q * q ^ 2 := by rw [Fintype.card_option]; gcongr <;> omega
      _ = _ := by ring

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
  refine h.tensor_liouville_prop_lem_132 (D := 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 ⊕ MatrixLinearProductsNs 𝓛 × Bool) (fun y p k => y (rk p k))
    (fun y => Sum.elim (fun p => Sum.elim (fun k => y (rk p (.inl k))) 0) fun i =>
      Sum.elim 0 (Sum.elim (fun k => y (convexMeasureDef_652 i.1 k)) fun _ => y (convexMeasureDef_652 i.1 none) * propIndicator (i.2 = true)))
    (fun y => Sum.elim (fun p k => y (rk p (.inl (k.elim (.inl true) .inr)))) fun i k =>
      y (convexMeasureDef_652 i.1 none) * coreArithmeticDef_1988 (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun _ _ => .polynomialRingsDef_42 _) ?_ ?_ (inj_prop_lem_214 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574) (fun x z => coreArithmeticDef_1988 (z.bind (IsCoreArithmeticExistsPred320 ν (coreArithmeticDef_680 x))))
    (fun x p => tg x p.1 p.2) (fun x => Sum.elim (fun p => ((tg x p.1 p.2).bind Sum.getLeft?).map .inl)
      fun i => (coreArithmeticDef_680 x i.1).map fun t => .inr (t, i.2))
    (fun x hx p => funext (hk x hx p)) (fun x hx => ?_) (fun x hx p => ?_) (by simp at h1 ⊢; omega) h2
    (by simp; omega) h4 (by omega)
  · rintro (p | i) (k | k | k)
    exacts [.polynomialRingsDef_42 _, .const _, .const _, .const _, .polynomialRingsDef_42 _, (LinearRecurrenceNs152.polynomialRingsDef_42 _).map (· * _)]
  · rintro (p | i) k
    exacts [.polynomialRingsDef_42 _, (LinearRecurrenceNs152.polynomialRingsDef_42 _).map (· * _)]
  · rintro (p | ⟨i, b⟩) <;> simp only [Sum.elim_inl, Sum.elim_inr, hk x hx, hr x hx, coreArithmeticDef_2358]
    · rcases (tg x p.1 p.2).bind Sum.getLeft? with _ | o
      · refine ⟨funext ?_, funext fun k => congrFun (abs_exists_lem_458 ν) _⟩
        rintro (k | k | k) <;> simp [c0]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c0]
        · rw [Option.map_some, Option.bind_some, core_arithmetic_eq_lem_20766 (ho x hx)]; cases k <;> rfl
    · rcases e : coreArithmeticDef_680 x i with _ | t
      · refine ⟨funext ?_, funext fun k => by simp [c0, coreArithmeticDef_1988]⟩
        rintro (k | k | k) <;> simp [c0, abs_exists_lem_458]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c1, abs_exists_lem_458]
        · rw [Option.map_some, Option.bind_some, core_arithmetic_eq_lem_22644 (ho x hx) e, c1, one_mul]
  · rcases e : tg x p.1 p.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl p, by simp [e]⟩
    · exact ⟨.inl p, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (core_arithmetic_iff_lem_242 (ho x hx) (hw x hx) t b).2 ⟨_, _, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩

lemma core_arithmetic_eq_lem_25264 (h : CoreArithmeticNs2528 ArtinGaloisNs636 s a) (k₀ : κ) (matrixLinearDef_666 : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 → Option 𝓛.WittSubspaceNs754 → κ)
    (hs : ∀ x, ArtinGaloisNs636 x → ∀ p k, a x (matrixLinearDef_666 p k) = coreArithmeticDef_1988 ((coreArithmeticDef_2476 ν (coreArithmeticDef_680 x) (artin_galois_le_lem_820 x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.MatrixLinearNs1586 + card (𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : CoreArithmeticNs2528 ArtinGaloisNs636 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.MatrixLinearNs1586 × Option (Fin 𝓛.b) =>
      injDef_126 ((coreArithmeticDef_2476 ν (coreArithmeticDef_680 x) (artin_galois_le_lem_820 x) (tg x)).IsCoreArithmeticExistsPred54 p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.tensor_liouville_prop_lem_132 (D := Option (𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906)) (σ := σ) (N := N) (q := q)
    (fun y (n : 𝓛.MatrixLinearNs1586) k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (convexMeasureDef_652 (n.1, r.1) none)) fun _ => 1) *
      coreArithmeticDef_1988 (some n) k)
    (fun y d => d.elim 0 fun p k => y (matrixLinearDef_666 p k)) (fun y d => d.elim 0 fun p k => y (matrixLinearDef_666 p none) * injDef_126 (some p.1.2.1) k)
    ?_ ?_ ?_ inj_abs_eq_lem_12 (fun x z => injDef_126 (z.bind (coreArithmeticDef_2476 ν (coreArithmeticDef_680 x) (artin_galois_le_lem_820 x) (tg x)).IsCoreArithmeticExistsPred54))
    (fun x n => (coreArithmeticDef_64 ν (coreArithmeticDef_680 x) n).map fun _ => n)
    (fun x d => d.bind fun p => (coreArithmeticDef_2476 ν (coreArithmeticDef_680 x) (artin_galois_le_lem_820 x) (tg x)).src p.1 p.2)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx n => ?_) (by rw [Fintype.card_option]; omega) h2
    (by simp; omega) h4 (by omega)).le le_rfl fun x hx => congrArg _ (funext fun p => ?_)
  · rintro ⟨g, w | r | c⟩ k
    exacts [.const _, (LinearRecurrenceNs152.polynomialRingsDef_42 _).map (· * _), .const _]
  · rintro (_ | p) k
    exacts [.const _, .polynomialRingsDef_42 _]
  · rintro (_ | p) k
    exacts [.const _, (LinearRecurrenceNs152.polynomialRingsDef_42 _).map (· * _)]
  · rintro ⟨g, w | r | c⟩ <;> funext k <;> simp only [coreArithmeticDef_64, Sum.elim_inl, Sum.elim_inr, hr x hx]
    · simp
    · cases coreArithmeticDef_680 x (g, r.1) <;> simp [c0, c1, coreArithmeticDef_1988]
    · simp
  · rintro (_ | p)
    · exact ⟨rfl, rfl⟩
    refine ⟨funext (hs x hx p), funext fun k => ?_⟩
    simp only [Option.elim_some, Option.bind_some, hs x hx]
    rcases e : (coreArithmeticDef_2476 ν (coreArithmeticDef_680 x) (artin_galois_le_lem_820 x) (tg x)).src p.1 p.2 with _ | n
    · simp [coreArithmeticDef_1988, injDef_126]
    · simp [coreArithmeticDef_1988, core_arithmetic_eq_lem_12696 (ho x hx) (hw x hx) e]
  · rcases e : coreArithmeticDef_64 ν (coreArithmeticDef_680 x) n with _ | z
    · exact ⟨none, rfl⟩
    · obtain ⟨j, t, b⟩ := abs_exists_lem_56 (ho x hx) (hw x hx) e
      exact ⟨some (j, t), (core_arithmetic_iff_lem_624 (ho x hx)).2 ⟨z, b, e⟩⟩
  · rcases e : coreArithmeticDef_64 ν (coreArithmeticDef_680 x) p.1 with _ | z
    · rw [(abs_iff_lem_4 (ho x hx) (hw x hx)).2 e]; rfl
    · rfl

omit ho convexMeasureDef_652 hr in
theorem control (hF : CoreArithmeticNs2252 s fun x => coreArithmeticDef_614 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574 (artin_galois_le_lem_820 x) (tg x))
    (hc : ∀ x, ArtinGaloisNs636 x → #{p : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.ArtinGaloisNs2632 * 2 ^ 𝓛.T)
    (h1 : CombinatoricsGraphNs838 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card CombinatoricsGraphNs618 + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    CoreArithmeticNs2528 ArtinGaloisNs636 (s + N * q ^ 100) fun x (y : BitHypercube 𝓛.T × Option _) =>
      y.2.elim 1 ((coreArithmeticDef_2476 ν (coreArithmeticDef_1758 (tg x)) (artin_galois_le_lem_820 x) (tg x)).coreArithmeticDef_102 y.1) := by
  have ho := fun x hx => core_arithmetic_prop_of_abs_lem_16 (hw x hx) (hc x hx)
  have n1 := h1.core_arithmetic_le_lem_12
  have polynomial_rings_not_lem_24 := h1.core_arithmetic_le_lem_6
  have matrixLinearDef_936 := (hF.on (ArtinGaloisNs636 := ArtinGaloisNs636)).core_arithmetic_eq_lem_22220 (g := fun _ (_ : Unit) => 1) (CoreArithmeticNs2252.core_arithmetic_eq_lem_1902 Empty.elim fun _ => 1) fun _ _ => rfl
  have g1 := core_arithmetic_eq_lem_10688 (tg := tg) (ν := ν) (N := 3 * N) (q := q) matrixLinearDef_936 c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have g2 := core_arithmetic_prop_lem_544 (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) g1 (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have coreArithmeticDef_2204 := core_arithmetic_eq_lem_25264 (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) g2 (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (coreArithmeticDef_2204.proj fun y : BitHypercube 𝓛.T × Option _ => y.2.elim (.inl (.inl (.inl (.inr ())))) (Sum.elim
    (fun k => k.2.elim (fun i => .inl (.inl (.inl (.inl ((y.1, k.1), .inl i)))))
      fun i => .inl (.inr (((y.1, k.1), i.1), i.2))) fun k => .inr ((y.1, k.1), k.2))).le
    (h1.matrix_linear_eq_lem_60 (by omega)) fun x _ => funext ?_
  rintro ⟨g, _ | ⟨j, i | ⟨i, k⟩⟩ | ⟨n, k⟩⟩
  · rfl
  · rfl
  · simp only [WittSubspaceNs422.coreArithmeticDef_102, coreArithmeticDef_1988, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    cases WittSubspaceNs422.src _ _ _ <;> rfl
  · simp only [WittSubspaceNs422.coreArithmeticDef_102, injDef_126, Option.elim_some, Sum.elim_inr]
    cases WittSubspaceNs422.IsCoreArithmeticExistsPred54 _ _ <;> rfl

end CoreArithmeticNs3426
end
end PlacedTensorLiouville.PlaquetteModels
