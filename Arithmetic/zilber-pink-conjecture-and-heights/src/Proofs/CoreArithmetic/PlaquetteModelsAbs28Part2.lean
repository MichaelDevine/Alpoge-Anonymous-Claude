module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticPred32Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
noncomputable section

lemma CoreArithmeticLawsNs.absDef_28 {p : CoreArithmeticStruct58} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R]
    {f : X → ConvexMeasureNs1494} {convexMeasureDef_462 : R → Option (ℕ × Bool)} {V : (R → F) → X → ConvexMeasureNs1494} (H : CoreArithmeticLawsNs p k f convexMeasureDef_462 V)
    (e : X' ≃ X) :
    CoreArithmeticLawsNs p k (fun x => f (e x)) convexMeasureDef_462 fun κ x => V κ (e x) := by
  unfold CoreArithmeticLawsNs at H ⊢
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  have e1 : ∀ {M : Type} [AddCommMonoid M] (g : (Q → X) → M),
      ∑ y, g y = ∑ x : Q → X', g fun q => e (x q) := fun g =>
    (Fintype.sum_equiv (.piCongrRight fun _ => e) _ g fun _ => rfl).symm
  simpa only [e1, Equiv.symm_apply_apply] using H.2 Q hQ (fun y => L fun q => e.symm (y q))
    (fun _ => hL _) (by simpa only [e1, Equiv.symm_apply_apply])

namespace CoreArithmeticNs1576
variable {MatrixLinearNs1324 coreArithmeticDef_830 S sumDef_210 CombinatoricsGraphNs618 : Type} {l : ℕ}

abbrev MatrixLinearBaseNs (S MatrixLinearNs1324 : Type) (l : ℕ) := Bool × S × BitHypercube l ⊕ MatrixLinearNs1324 × BitHypercube l

def name (nm : S → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830)) : MatrixLinearBaseNs S MatrixLinearNs1324 l → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830) × BitHypercube l :=
  Sum.elim (fun a => (cond a.1 (nm a.2.1) none, a.2.2)) fun a => (some (.inl a.1), a.2)

def combinatoricsGraphDef_2 (v : S → ArtinGaloisJoinNs l) (x : MatrixLinearNs1324 → ArtinGaloisJoinNs l) : MatrixLinearBaseNs S MatrixLinearNs1324 l → F :=
  Sum.elim (fun a => cond a.1 (v a.2.1 a.2.2) 0) fun a => x a.1 a.2

def Deduction (nm : S → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830)) (v : S → ArtinGaloisJoinNs l) (x : MatrixLinearNs1324 → ArtinGaloisJoinNs l) : Prop :=
  ∀ a b : MatrixLinearBaseNs S MatrixLinearNs1324 l, name nm a = name nm b → combinatoricsGraphDef_2 v x a = combinatoricsGraphDef_2 v x b

lemma core_arithmetic_eq_lem_13488 (nm : S → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830)) (x : MatrixLinearNs1324 → ArtinGaloisJoinNs l) (y : coreArithmeticDef_830 → ArtinGaloisJoinNs l) :
    Deduction nm (fun s => (nm s).elim 0 (Sum.elim x y)) x := by
  rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) (⟨_ | _, t, q⟩ | ⟨o', q⟩) h <;> simp_all [name, combinatoricsGraphDef_2] <;>
    simp [← h.1]

lemma Deduction.artinGaloisDef_14 {nm : S → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830)} {v : S → ArtinGaloisJoinNs l} {x : MatrixLinearNs1324 → ArtinGaloisJoinNs l} (h : Deduction nm v x) :
    ∃ y : coreArithmeticDef_830 → ArtinGaloisJoinNs l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧
      ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if h : ∃ s, nm s = some (.inr t) then v h.choose else 0,
    fun t ht => dif_neg fun ⟨s, hs⟩ => ht s hs, fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (by simp [name, hs])
  · exact h (.inl (true, s, p)) (.inr (o, p)) (by simp [name, hs])
  · have hx : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dif_pos hx]
    exact h (.inl (true, s, p)) (.inl (true, hx.choose, p)) (by simp [name, hs, hx.choose_spec])

def tensorLiouvilleDef_16 (artinGaloisDef_1328 : Option MatrixLinearNs1324 → sumDef_210 → F) (mvpolyPolyDef_574 : Option coreArithmeticDef_830 → CombinatoricsGraphNs618 → F) (n : Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830) × BitHypercube l) :
    (sumDef_210 ⊕ CombinatoricsGraphNs618) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (artinGaloisDef_1328 (n.1.bind Sum.getLeft?)) (mvpolyPolyDef_574 (n.1.bind Sum.getRight?))) n.2

lemma abs_lt_lem_328 (artinGaloisDef_1328 : Option MatrixLinearNs1324 ↪ (sumDef_210 → F)) (mvpolyPolyDef_574 : Option coreArithmeticDef_830 ↪ (CombinatoricsGraphNs618 → F)) :
    (tensorLiouvilleDef_16 (l := l) artinGaloisDef_1328 mvpolyPolyDef_574).Injective := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  have h1 := artinGaloisDef_1328.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := mvpolyPolyDef_574.injective (funext fun k => congrFun h (.inl (.inr k)))
  obtain rfl : p = q := funext fun k => congrFun h (.inr k)
  clear h
  rcases a with _ | a | a <;> rcases b with _ | b | b <;> simp_all

variable {coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 : Type}

def IsCoreArithmeticIffPred52 (tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) (s : coreArithmeticDef_770 × PolynomialRingsNs1906) : Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma core_arithmetic_iff_lem_808 {tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)} {t : coreArithmeticDef_830} :
    (∀ s, IsCoreArithmeticIffPred52 tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [IsCoreArithmeticIffPred52, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hj : tg j s with _ | o | ⟨t', b⟩ <;> simp [IsCoreArithmeticIffPred52, hj] at e
  exact h b j s (e ▸ hj)

lemma core_arithmetic_eq_lem_16242 (tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) (x : MatrixLinearNs1324 → ArtinGaloisJoinNs l) (y : coreArithmeticDef_830 → ArtinGaloisJoinNs l)
    (j : coreArithmeticDef_770) (s : PolynomialRingsNs1906) :
    (IsCoreArithmeticIffPred52 tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  simp only [IsCoreArithmeticIffPred52]
  rcases tg j s with _ | o | ⟨t, b⟩ <;> rfl

def core_arithmetic_le_lem_12 (w : coreArithmeticDef_770 × (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) → F) (s : coreArithmeticDef_770 × PolynomialRingsNs1906) : ArtinGaloisJoinNs l := fun p => w (s.1, .inr (s.2, p))

def ConvexMeasureNs718 (artin_galois_le_lem_820 : coreArithmeticDef_770 → CoreArithmeticNs428 → F) (tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) (x : MatrixLinearNs1324 → ArtinGaloisJoinNs l)
    (w : coreArithmeticDef_770 × (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) → F) : Prop :=
  (∀ k : coreArithmeticDef_770 × CoreArithmeticNs428, w (k.1, .inl k.2) = artin_galois_le_lem_820 k.1 k.2) ∧ Deduction (IsCoreArithmeticIffPred52 tg) (core_arithmetic_le_lem_12 w) x

lemma sum_prod_eq_lem_160 [Fintype coreArithmeticDef_830] [Fintype coreArithmeticDef_770] [Fintype CoreArithmeticNs428] [Fintype PolynomialRingsNs1906]
    {E : (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l → F) → ConvexMeasureNs1494} {artin_galois_le_lem_820 : coreArithmeticDef_770 → CoreArithmeticNs428 → F} {tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)}
    {v : (MatrixLinearNs1324 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (h : IsCoreArithmeticPropPred32 E artin_galois_le_lem_820 tg v) (x : MatrixLinearNs1324 → ArtinGaloisJoinNs l) :
    v x = ∑ w, propIndicator (ConvexMeasureNs718 artin_galois_le_lem_820 tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2 x]
  refine sum_eq_lem_930 (fun y k => Sum.elim (artin_galois_le_lem_820 k.1)
    (fun p => (tg k.1 p.1).elim 0 (Sum.elim x fun t => y t.1) p.2) k.2) ?_ ?_ ?_
  · intro y _
    refine ⟨⟨fun _ => rfl, ?_⟩, rfl⟩
    convert core_arithmetic_eq_lem_13488 (IsCoreArithmeticIffPred52 tg) x y using 1
    exact funext fun s => (core_arithmetic_eq_lem_16242 tg x y s.1 s.2).symm
  · intro a b ha hb he
    funext t
    by_cases ht : ∀ c j s, tg j s ≠ some (.inr (t, c))
    · rw [ha t ht, hb t ht]
    · push_neg at ht
      obtain ⟨c, j, s, hjs⟩ := ht
      exact funext fun p => by simpa [hjs] using congrFun he (j, .inr (s, p))
  · intro w hw
    obtain ⟨y, hy0, hy⟩ := hw.2.artinGaloisDef_14
    refine ⟨y, fun t ht => hy0 t (core_arithmetic_iff_lem_808.2 ht), funext fun ⟨j, k⟩ => ?_⟩
    rcases k with a | ⟨s, p⟩
    · exact (hw.1 (j, a)).symm
    · have e := congrFun (hy (j, s)) p
      rw [core_arithmetic_eq_lem_16242] at e
      exact e.symm

abbrev IsCoreArithmeticEqPred2074 (coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 sumDef_210 CombinatoricsGraphNs618 : Type) := coreArithmeticDef_770 × (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × (sumDef_210 ⊕ CombinatoricsGraphNs618 ⊕ Unit))

def tensorLiouvilleDef (artinGaloisDef_1328 : Option MatrixLinearNs1324 → sumDef_210 → F) (c : IsCoreArithmeticEqPred2074 coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 sumDef_210 CombinatoricsGraphNs618 → F) :
    MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l → (sumDef_210 ⊕ CombinatoricsGraphNs618) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0)
    a.2.2) fun a => Sum.elim (Sum.elim (artinGaloisDef_1328 (some a.1)) 0) a.2

lemma core_arithmetic_eq_lem_18578 {artinGaloisDef_1328 : Option MatrixLinearNs1324 → sumDef_210 → F} {mvpolyPolyDef_574 : Option coreArithmeticDef_830 → CombinatoricsGraphNs618 → F} (h0 : artinGaloisDef_1328 none = 0)
    (h_deriv_hyp_28 : mvpolyPolyDef_574 none = 0) (artin_galois_le_lem_820 : coreArithmeticDef_770 → CoreArithmeticNs428 → F) (tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool))
    (a : MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l) :
    tensorLiouvilleDef artinGaloisDef_1328 (coreArithmeticDef_614 artinGaloisDef_1328 mvpolyPolyDef_574 artin_galois_le_lem_820 tg) a = tensorLiouvilleDef_16 artinGaloisDef_1328 mvpolyPolyDef_574 (name (IsCoreArithmeticIffPred52 tg) a) := by
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> ext ((k | k) | k) <;>
    simp [tensorLiouvilleDef, coreArithmeticDef_614, tensorLiouvilleDef_16, name, IsCoreArithmeticIffPred52, *] <;>
    rcases tg j s with _ | o | ⟨t, b⟩ <;> simp [*]

def PolynomialRingsNs1380 (artinGaloisDef_1328 : Option MatrixLinearNs1324 → sumDef_210 → F) (c : IsCoreArithmeticEqPred2074 coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 sumDef_210 CombinatoricsGraphNs618 → F) (x : MatrixLinearNs1324 → ArtinGaloisJoinNs l)
    (w : coreArithmeticDef_770 × (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) → F) : Prop :=
  (∀ k : coreArithmeticDef_770 × CoreArithmeticNs428, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l, tensorLiouvilleDef artinGaloisDef_1328 c a = tensorLiouvilleDef artinGaloisDef_1328 c b → combinatoricsGraphDef_2 (core_arithmetic_le_lem_12 w) x a = combinatoricsGraphDef_2 (core_arithmetic_le_lem_12 w) x b

lemma core_arithmetic_iff_lem_622 {artinGaloisDef_1328 : Option MatrixLinearNs1324 ↪ (sumDef_210 → F)} {mvpolyPolyDef_574 : Option coreArithmeticDef_830 ↪ (CombinatoricsGraphNs618 → F)} (h0 : artinGaloisDef_1328 none = 0)
    (h_deriv_hyp_28 : mvpolyPolyDef_574 none = 0) (artin_galois_le_lem_820 : coreArithmeticDef_770 → CoreArithmeticNs428 → F) (tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool))
    (x : MatrixLinearNs1324 → ArtinGaloisJoinNs l) (w : coreArithmeticDef_770 × (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) → F) :
    PolynomialRingsNs1380 artinGaloisDef_1328 (coreArithmeticDef_614 artinGaloisDef_1328 mvpolyPolyDef_574 artin_galois_le_lem_820 tg) x w ↔ ConvexMeasureNs718 artin_galois_le_lem_820 tg x w := by
  simp [PolynomialRingsNs1380, ConvexMeasureNs718, Deduction, coreArithmeticDef_614, core_arithmetic_eq_lem_18578 h0 h_deriv_hyp_28, (abs_lt_lem_328 artinGaloisDef_1328 mvpolyPolyDef_574).eq_iff]

lemma core_arithmetic_prop_lem_1990 [Fintype MatrixLinearNs1324] [Fintype coreArithmeticDef_770] [Fintype CoreArithmeticNs428] [Fintype PolynomialRingsNs1906] [Fintype sumDef_210] [Fintype CombinatoricsGraphNs618]
    {ι : Type} {σ : ℕ} (artinGaloisDef_1328 : Option MatrixLinearNs1324 → sumDef_210 → F) (rc : IsCoreArithmeticEqPred2074 coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 sumDef_210 CombinatoricsGraphNs618 → ι)
    (convexMeasureDef_866 : MatrixLinearNs1324 × BitHypercube l → ι) (rw : coreArithmeticDef_770 × (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) → ι)
    (hσ : card (MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l) ≤ 2 ^ σ) :
    IsTensorLiouvilleEqPred58 (card (coreArithmeticDef_770 × CoreArithmeticNs428) + 1000 * card (MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l) * (card sumDef_210 + card CombinatoricsGraphNs618 + l + 2) *
      (σ + 1) ^ 2)
      fun z : ι → F =>
        propIndicator (PolynomialRingsNs1380 artinGaloisDef_1328 (fun k => z (rc k)) (fun o p => z (convexMeasureDef_866 (o, p))) fun k => z (rw k)) := by
  letI : Val := Val.witt_subspace_exists_lem_2
  have hι : ∀ a : MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l, Nonempty ι := by
    rintro (⟨_, s, p⟩ | a)
    exacts [⟨rw (s.1, .inr (s.2, p))⟩, ⟨convexMeasureDef_866 a⟩]
  have hA := card_eq_lem_458 fun k : coreArithmeticDef_770 × CoreArithmeticNs428 => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (rw (k.1, .inl k.2)))
    (LinearRecurrenceNs152.polynomialRingsDef_42 (rc (k.1, .inl k.2))) (LinearRecurrenceNs152.polynomialRingsDef_42 (rc (k.1, .inl k.2))) fun a b _ => a = b
  have hB := tensor_liouville_eq_lem_876 _ _ _ Unit σ (fun z a => tensorLiouvilleDef artinGaloisDef_1328 (fun k => z (rc k)) a)
    (fun z a _ => combinatoricsGraphDef_2 (core_arithmetic_le_lem_12 fun k => z (rw k)) (fun o p => z (convexMeasureDef_866 (o, p))) a) hσ
    (fun a k => by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;> dsimp [tensorLiouvilleDef] <;>
        first | exact LinearRecurrenceNs152.polynomialRingsDef_42 _ | exact LinearRecurrenceNs152.const _)
    (fun a _ => by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> dsimp [combinatoricsGraphDef_2, core_arithmetic_le_lem_12] <;>
        first | exact LinearRecurrenceNs152.polynomialRingsDef_42 _ | exact LinearRecurrenceNs152.const _)
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_780 hA hB) ?_) fun z => core_arithmetic_eq_lem_7614 ?_
  · simp [add_assoc]
  · simp only [PolynomialRingsNs1380, funext_iff, forall_const]

lemma core_arithmetic_le_lem_870 [Fintype MatrixLinearNs1324] [Fintype coreArithmeticDef_770] [Fintype CoreArithmeticNs428] [Fintype PolynomialRingsNs1906] :
    card (MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l) ≤ 2 * (card coreArithmeticDef_770 * card (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) + card (MatrixLinearNs1324 × BitHypercube l)) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  nlinarith

lemma core_arithmetic_le_lem_5750 [Fintype coreArithmeticDef_770] [Fintype CoreArithmeticNs428] [Fintype PolynomialRingsNs1906] (Λ : ℕ) :
    card (IsCoreArithmeticEqPred2074 coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 (Fin Λ) (Fin Λ)) ≤ card coreArithmeticDef_770 * card (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) * (2 * Λ + 1) := by
  have hB : 1 ≤ card (BitHypercube l) := Fintype.card_pos
  simp only [IsCoreArithmeticEqPred2074, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.zero_le (card coreArithmeticDef_770 * card CoreArithmeticNs428 * Λ),
    Nat.mul_le_mul_left (card coreArithmeticDef_770 * card PolynomialRingsNs1906 * (2 * Λ + 1)) hB]

lemma matrix_linear_le_lem_2 [Fintype MatrixLinearNs1324] [Fintype coreArithmeticDef_770] [Fintype CoreArithmeticNs428] [Fintype PolynomialRingsNs1906] (Λ : ℕ) :
    card (IsCoreArithmeticEqPred2074 coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 (Fin Λ) (Fin Λ)) + (card (coreArithmeticDef_770 × CoreArithmeticNs428) +
      1000 * card (MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card coreArithmeticDef_770 * card (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) + card (MatrixLinearNs1324 × BitHypercube l) + 1) * (Λ + l + 1) ^ 3 := by
  have h1 := core_arithmetic_le_lem_5750 (coreArithmeticDef_770 := coreArithmeticDef_770) (CoreArithmeticNs428 := CoreArithmeticNs428) (PolynomialRingsNs1906 := PolynomialRingsNs1906) (l := l) Λ
  have h2 := core_arithmetic_le_lem_870 (coreArithmeticDef_770 := coreArithmeticDef_770) (CoreArithmeticNs428 := CoreArithmeticNs428) (PolynomialRingsNs1906 := PolynomialRingsNs1906) (MatrixLinearNs1324 := MatrixLinearNs1324) (l := l)
  have h3 : card (coreArithmeticDef_770 × CoreArithmeticNs428) ≤ card coreArithmeticDef_770 * card (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) := by
    simp only [Fintype.card_prod, Fintype.card_sum]
    exact Nat.mul_le_mul_left _ (by omega)
  generalize card coreArithmeticDef_770 * card (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) = A at *
  generalize card (MatrixLinearNs1324 × BitHypercube l) = G at *
  have h4 : A * (2 * Λ + 2) ≤ (A + G + 1) * (3 * (Λ + l + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : 1000 * card (MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤
      1000 * (2 * (A + G + 1)) * (2 * (Λ + l + 1)) * (Λ + l + 1) ^ 2 := by
    gcongr <;> omega
  linarith [Nat.zero_le ((A + G + 1) * (Λ + l + 1) ^ 3), Nat.mul_le_mul_left
    ((A + G + 1) * (3 * (Λ + l + 1))) (Nat.one_le_pow 2 (Λ + l + 1) (by omega))]

lemma core_arithmetic_eq_lem_23790 [Fintype MatrixLinearNs1324] [Fintype coreArithmeticDef_830] [Fintype coreArithmeticDef_770] [Fintype CoreArithmeticNs428] [Fintype PolynomialRingsNs1906] {R X : Type} {Λ s : ℕ}
    (e : X ≃ MatrixLinearNs1324 × BitHypercube l) {artinGaloisDef_1328 : Option MatrixLinearNs1324 ↪ (Fin Λ → F)} {mvpolyPolyDef_574 : Option coreArithmeticDef_830 ↪ (Fin Λ → F)}
    (h0 : artinGaloisDef_1328 none = 0) (h_deriv_hyp_28 : mvpolyPolyDef_574 none = 0) {artin_galois_le_lem_820 : (R → F) → coreArithmeticDef_770 → CoreArithmeticNs428 → F}
    {tg : (R → F) → coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)}
    (hF : CoreArithmeticNs2252 s fun κ => coreArithmeticDef_614 artinGaloisDef_1328 mvpolyPolyDef_574 (artin_galois_le_lem_820 κ) (tg κ)) (hΛ : card (MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l) ≤ 2 ^ Λ) :
    IsTensorLiouvilleEqPred58 (s + 10 ^ 6 * (card coreArithmeticDef_770 * card (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) + card (MatrixLinearNs1324 × BitHypercube l) + 1) *
      (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ coreArithmeticDef_770 × (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) → F => propIndicator (ConvexMeasureNs718 (artin_galois_le_lem_820 fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p)))))
        fun k => z (.inr k)) := by
  letI : Val := Val.witt_subspace_exists_lem_2
  have h := CoreArithmeticNs2252.use (hF.core_arithmetic_eq_lem_22754 (Sum.inl ∘ Sum.inl)) (core_arithmetic_prop_lem_1990 artinGaloisDef_1328 Sum.inr
    (fun o => Sum.inl (Sum.inl (Sum.inr (e.symm o)))) (fun k => Sum.inl (Sum.inr k)) hΛ)
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 h ?_) fun z =>
    core_arithmetic_eq_lem_7614 (core_arithmetic_iff_lem_622 h0 h_deriv_hyp_28 _ _ _ _).symm
  simp only [Fintype.card_fin]
  linarith [matrix_linear_le_lem_2 (coreArithmeticDef_770 := coreArithmeticDef_770) (CoreArithmeticNs428 := CoreArithmeticNs428) (PolynomialRingsNs1906 := PolynomialRingsNs1906) (MatrixLinearNs1324 := MatrixLinearNs1324) (l := l) Λ]

end CoreArithmeticNs1576
end
end PlacedTensorLiouville.PlaquetteModels
