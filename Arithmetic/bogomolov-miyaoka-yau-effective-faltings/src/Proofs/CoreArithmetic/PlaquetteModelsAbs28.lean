module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticPred32

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
noncomputable section

lemma CoreArithmeticLawsNs.absDef_28 {p : CoreArithmeticStruct58} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R] {f : X → ConvexMeasureNs1494}
    {convexMeasureDef_462 : R → Option (ℕ × Bool)} {V : (R → F) → X → ConvexMeasureNs1494} (H : CoreArithmeticLawsNs p k f convexMeasureDef_462 V) (e : X' ≃ X) :
    CoreArithmeticLawsNs p k (fun x => f (e x)) convexMeasureDef_462 fun κ x => V κ (e x) := by
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  let E : (Q → X') ≃ (Q → X) := Equiv.piCongrRight fun _ => e
  have key := H.2 Q hQ (fun x => L (E.symm x)) (fun x => hL _) (by rwa [E.symm.sum_comp fun x => norm_integral_eq_of_measurable_lem p.MatrixLinearNs718.D (L x)])
  rw [← E.sum_comp, ← E.sum_comp] at key
  simp only [Equiv.symm_apply_apply] at key
  exact key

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
  have key : ∀ a : MatrixLinearBaseNs S MatrixLinearNs1324 l, combinatoricsGraphDef_2 (fun s => (nm s).elim 0 (Sum.elim x y)) x a =
      (name nm a).1.elim 0 (Sum.elim x y) (name nm a).2 := by
    rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) <;> rfl
  intro a b h
  rw [key, key, h]

lemma Deduction.artinGaloisDef_14 {nm : S → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830)} {v : S → ArtinGaloisJoinNs l} {x : MatrixLinearNs1324 → ArtinGaloisJoinNs l} (h : Deduction nm v x) :
    ∃ y : coreArithmeticDef_830 → ArtinGaloisJoinNs l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧ ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if ht : ∃ s, nm s = some (.inr t) then v ht.choose else 0,
    fun t ht => dite_eq_right (not_exists.2 ht), fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (Prod.ext hs rfl)
  · exact h (.inl (true, s, p)) (.inr (o, p)) (Prod.ext hs rfl)
  · have ht : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dite_eq_left ht]
    exact h (.inl (true, s, p)) (.inl (true, ht.choose, p)) (Prod.ext (hs.trans ht.choose_spec.symm) rfl)

def tensorLiouvilleDef_16 (artinGaloisDef_1328 : Option MatrixLinearNs1324 → sumDef_210 → F) (mvpolyPolyDef_574 : Option coreArithmeticDef_830 → CombinatoricsGraphNs618 → F) (n : Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830) × BitHypercube l) :
    (sumDef_210 ⊕ CombinatoricsGraphNs618) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (artinGaloisDef_1328 (n.1.bind Sum.getLeft?)) (mvpolyPolyDef_574 (n.1.bind Sum.getRight?))) n.2

lemma abs_lt_lem_328 (artinGaloisDef_1328 : Option MatrixLinearNs1324 ↪ (sumDef_210 → F)) (mvpolyPolyDef_574 : Option coreArithmeticDef_830 ↪ (CombinatoricsGraphNs618 → F)) :
    (tensorLiouvilleDef_16 (l := l) artinGaloisDef_1328 mvpolyPolyDef_574).Injective := by
  rintro ⟨n, p⟩ ⟨n', p'⟩ h
  have h1 := artinGaloisDef_1328.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := mvpolyPolyDef_574.injective (funext fun k => congrFun h (.inl (.inr k)))
  refine Prod.ext ?_ (funext fun k => congrFun h (.inr k))
  rcases n with _ | _ | _ <;> rcases n' with _ | _ | _ <;> simp_all

variable {coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 : Type}

def IsCoreArithmeticIffPred52 (tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) (s : coreArithmeticDef_770 × PolynomialRingsNs1906) : Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma core_arithmetic_iff_lem_808 {tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)} {t : coreArithmeticDef_830} :
    (∀ s, IsCoreArithmeticIffPred52 tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [IsCoreArithmeticIffPred52, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hs : tg j s with _ | o | ⟨t', b⟩ <;> simp [IsCoreArithmeticIffPred52, hs] at e
  exact h b j s (e ▸ hs)

lemma core_arithmetic_eq_lem_16242 (tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) (x : MatrixLinearNs1324 → ArtinGaloisJoinNs l) (y : coreArithmeticDef_830 → ArtinGaloisJoinNs l) (j : coreArithmeticDef_770) (s : PolynomialRingsNs1906) :
    (IsCoreArithmeticIffPred52 tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  unfold IsCoreArithmeticIffPred52
  rcases tg j s with _ | _ | _ <;> rfl

def core_arithmetic_le_lem_12 (w : coreArithmeticDef_770 × (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) → F) (s : coreArithmeticDef_770 × PolynomialRingsNs1906) : ArtinGaloisJoinNs l := fun p => w (s.1, .inr (s.2, p))

def ConvexMeasureNs718 (artin_galois_le_lem_820 : coreArithmeticDef_770 → CoreArithmeticNs428 → F) (tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) (x : MatrixLinearNs1324 → ArtinGaloisJoinNs l)
    (w : coreArithmeticDef_770 × (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) → F) : Prop :=
  (∀ k : coreArithmeticDef_770 × CoreArithmeticNs428, w (k.1, .inl k.2) = artin_galois_le_lem_820 k.1 k.2) ∧ Deduction (IsCoreArithmeticIffPred52 tg) (core_arithmetic_le_lem_12 w) x

lemma sum_prod_eq_lem_160 [Fintype coreArithmeticDef_830] [Fintype coreArithmeticDef_770] [Fintype CoreArithmeticNs428] [Fintype PolynomialRingsNs1906] {E : (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l → F) → ConvexMeasureNs1494}
    {artin_galois_le_lem_820 : coreArithmeticDef_770 → CoreArithmeticNs428 → F} {tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)} {v : (MatrixLinearNs1324 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (h : IsCoreArithmeticPropPred32 E artin_galois_le_lem_820 tg v)
    (x : MatrixLinearNs1324 → ArtinGaloisJoinNs l) : v x = ∑ w, propIndicator (ConvexMeasureNs718 artin_galois_le_lem_820 tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2]
  simp only [← core_arithmetic_iff_lem_808, ← core_arithmetic_eq_lem_16242]
  refine sum_eq_lem_930 (fun y k => Sum.elim (artin_galois_le_lem_820 k.1) (fun p => (IsCoreArithmeticIffPred52 tg (k.1, p.1)).elim 0 (Sum.elim x y) p.2) k.2)
    (fun y _ => ⟨⟨fun _ => rfl, core_arithmetic_eq_lem_13488 _ x y⟩, rfl⟩) (fun y y' hy hy' e => funext fun t => ?_) fun w hw => ?_
  · by_cases ht : ∀ s, IsCoreArithmeticIffPred52 tg s ≠ some (.inr t)
    · rw [hy t ht, hy' t ht]
    · push Not at ht
      obtain ⟨⟨j, s⟩, ht⟩ := ht
      funext p
      simpa [ht] using congrFun e (j, .inr (s, p))
  · obtain ⟨y, hy, core_arithmetic_eq_lem_15176⟩ := hw.2.artinGaloisDef_14
    refine ⟨y, hy, funext ?_⟩
    rintro ⟨j, i | ⟨s, p⟩⟩
    exacts [(hw.1 (j, i)).symm, (congrFun (core_arithmetic_eq_lem_15176 (j, s)) p).symm]

abbrev IsCoreArithmeticEqPred2074 (coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 sumDef_210 CombinatoricsGraphNs618 : Type) := coreArithmeticDef_770 × (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × (sumDef_210 ⊕ CombinatoricsGraphNs618 ⊕ Unit))

def tensorLiouvilleDef (artinGaloisDef_1328 : Option MatrixLinearNs1324 → sumDef_210 → F) (c : IsCoreArithmeticEqPred2074 coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 sumDef_210 CombinatoricsGraphNs618 → F) : MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l → (sumDef_210 ⊕ CombinatoricsGraphNs618) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0) a.2.2)
    fun a => Sum.elim (Sum.elim (artinGaloisDef_1328 (some a.1)) 0) a.2

lemma core_arithmetic_eq_lem_18578 {artinGaloisDef_1328 : Option MatrixLinearNs1324 → sumDef_210 → F} {mvpolyPolyDef_574 : Option coreArithmeticDef_830 → CombinatoricsGraphNs618 → F} (h0 : artinGaloisDef_1328 none = 0) (h_deriv_hyp_28 : mvpolyPolyDef_574 none = 0)
    (artin_galois_le_lem_820 : coreArithmeticDef_770 → CoreArithmeticNs428 → F) (tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) (a : MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l) :
    tensorLiouvilleDef artinGaloisDef_1328 (coreArithmeticDef_614 artinGaloisDef_1328 mvpolyPolyDef_574 artin_galois_le_lem_820 tg) a = tensorLiouvilleDef_16 artinGaloisDef_1328 mvpolyPolyDef_574 (name (IsCoreArithmeticIffPred52 tg) a) := by
  funext k
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;>
    simp [tensorLiouvilleDef, tensorLiouvilleDef_16, name, IsCoreArithmeticIffPred52, coreArithmeticDef_614, h0, h_deriv_hyp_28]
  all_goals rcases tg j s with _ | _ | _ <;> rfl

def PolynomialRingsNs1380 (artinGaloisDef_1328 : Option MatrixLinearNs1324 → sumDef_210 → F) (c : IsCoreArithmeticEqPred2074 coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 sumDef_210 CombinatoricsGraphNs618 → F) (x : MatrixLinearNs1324 → ArtinGaloisJoinNs l)
    (w : coreArithmeticDef_770 × (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) → F) : Prop :=
  (∀ k : coreArithmeticDef_770 × CoreArithmeticNs428, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l, tensorLiouvilleDef artinGaloisDef_1328 c a = tensorLiouvilleDef artinGaloisDef_1328 c b → combinatoricsGraphDef_2 (core_arithmetic_le_lem_12 w) x a = combinatoricsGraphDef_2 (core_arithmetic_le_lem_12 w) x b

lemma core_arithmetic_iff_lem_622 {artinGaloisDef_1328 : Option MatrixLinearNs1324 ↪ (sumDef_210 → F)} {mvpolyPolyDef_574 : Option coreArithmeticDef_830 ↪ (CombinatoricsGraphNs618 → F)} (h0 : artinGaloisDef_1328 none = 0) (h_deriv_hyp_28 : mvpolyPolyDef_574 none = 0)
    (artin_galois_le_lem_820 : coreArithmeticDef_770 → CoreArithmeticNs428 → F) (tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) (x : MatrixLinearNs1324 → ArtinGaloisJoinNs l)
    (w : coreArithmeticDef_770 × (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) → F) : PolynomialRingsNs1380 artinGaloisDef_1328 (coreArithmeticDef_614 artinGaloisDef_1328 mvpolyPolyDef_574 artin_galois_le_lem_820 tg) x w ↔ ConvexMeasureNs718 artin_galois_le_lem_820 tg x w := by
  simp only [PolynomialRingsNs1380, core_arithmetic_eq_lem_18578 h0 h_deriv_hyp_28, (abs_lt_lem_328 artinGaloisDef_1328 mvpolyPolyDef_574).eq_iff]
  rfl

lemma core_arithmetic_prop_lem_1990 [Fintype MatrixLinearNs1324] [Fintype coreArithmeticDef_770] [Fintype CoreArithmeticNs428] [Fintype PolynomialRingsNs1906] [Fintype sumDef_210] [Fintype CombinatoricsGraphNs618] {ι : Type} {σ : ℕ}
    (artinGaloisDef_1328 : Option MatrixLinearNs1324 → sumDef_210 → F) (rc : IsCoreArithmeticEqPred2074 coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 sumDef_210 CombinatoricsGraphNs618 → ι) (convexMeasureDef_866 : MatrixLinearNs1324 × BitHypercube l → ι)
    (rw : coreArithmeticDef_770 × (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) → ι) (hσ : card (MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l) ≤ 2 ^ σ) :
    IsTensorLiouvilleEqPred58 (card (coreArithmeticDef_770 × CoreArithmeticNs428) + 1000 * card (MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l) * (card sumDef_210 + card CombinatoricsGraphNs618 + l + 2) * (σ + 1) ^ 2)
      fun z : ι → F => propIndicator (PolynomialRingsNs1380 artinGaloisDef_1328 (fun k => z (rc k)) (fun o p => z (convexMeasureDef_866 (o, p))) fun k => z (rw k)) := by
  let := Val.witt_subspace_exists_lem_2
  have cons := tensor_liouville_eq_lem_876 ι (MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l) ((sumDef_210 ⊕ CombinatoricsGraphNs618) ⊕ Fin l) Unit σ (fun z => tensorLiouvilleDef artinGaloisDef_1328 fun k => z (rc k))
    (fun z a _ => combinatoricsGraphDef_2 (core_arithmetic_le_lem_12 fun k => z (rw k)) (fun o p => z (convexMeasureDef_866 (o, p))) a) hσ ?_ ?_
  · refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_780 (card_eq_lem_458 fun k : coreArithmeticDef_770 × CoreArithmeticNs428 => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (rw (k.1, .inl k.2)))
      (LinearRecurrenceNs152.polynomialRingsDef_42 (rc (k.1, .inl k.2))) (LinearRecurrenceNs152.polynomialRingsDef_42 (rc (k.1, .inl k.2))) fun a b _ => a = b) cons) (by simp))
      fun z => core_arithmetic_eq_lem_7614 ?_
    simp only [PolynomialRingsNs1380, funext_iff (α := Unit), forall_const]
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) k
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _ <;> rcases k with k | k
      exacts [LinearRecurrenceNs152.const _, LinearRecurrenceNs152.const _, LinearRecurrenceNs152.polynomialRingsDef_42 _, LinearRecurrenceNs152.const _]
    · have : Nonempty ι := ⟨convexMeasureDef_866 (o, p)⟩
      exact LinearRecurrenceNs152.const _
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) _
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _
      exacts [LinearRecurrenceNs152.const _, LinearRecurrenceNs152.polynomialRingsDef_42 _]
    · exact LinearRecurrenceNs152.polynomialRingsDef_42 _

lemma core_arithmetic_le_lem_870 [Fintype MatrixLinearNs1324] [Fintype coreArithmeticDef_770] [Fintype CoreArithmeticNs428] [Fintype PolynomialRingsNs1906] :
    card (MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l) ≤ 2 * (card coreArithmeticDef_770 * card (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) + card (MatrixLinearNs1324 × BitHypercube l)) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, mul_add, mul_assoc]
  omega

lemma core_arithmetic_le_lem_5750 [Fintype coreArithmeticDef_770] [Fintype CoreArithmeticNs428] [Fintype PolynomialRingsNs1906] (Λ : ℕ) :
    card (IsCoreArithmeticEqPred2074 coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 (Fin Λ) (Fin Λ)) ≤ card coreArithmeticDef_770 * card (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) * (2 * Λ + 1) := by
  have hS : card PolynomialRingsNs1906 ≤ card PolynomialRingsNs1906 * card (BitHypercube l) := Nat.le_mul_of_pos_right _ Fintype.card_pos
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  rw [mul_assoc, add_mul]
  exact Nat.mul_le_mul_left _ (add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul hS (by omega)))

lemma matrix_linear_le_lem_2 [Fintype MatrixLinearNs1324] [Fintype coreArithmeticDef_770] [Fintype CoreArithmeticNs428] [Fintype PolynomialRingsNs1906] (Λ : ℕ) :
    card (IsCoreArithmeticEqPred2074 coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 (Fin Λ) (Fin Λ)) + (card (coreArithmeticDef_770 × CoreArithmeticNs428) +
      1000 * card (MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card coreArithmeticDef_770 * card (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) + card (MatrixLinearNs1324 × BitHypercube l) + 1) * (Λ + l + 1) ^ 3 := by
  obtain ⟨n, hn⟩ : ∃ n, n = card coreArithmeticDef_770 * card (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) + card (MatrixLinearNs1324 × BitHypercube l) + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Λ + l + 1 := ⟨_, rfl⟩
  have prop_fld_212 : m ≤ m ^ 3 := Nat.le_self_pow (by omega) _
  have h1 : card (IsCoreArithmeticEqPred2074 coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 (Fin Λ) (Fin Λ)) ≤ n * (2 * m ^ 3) :=
    (core_arithmetic_le_lem_5750 (l := l) Λ).trans (Nat.mul_le_mul (by omega) (by omega))
  have h2 : card (coreArithmeticDef_770 × CoreArithmeticNs428) ≤ n * m ^ 3 := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))
    rw [hn, Fintype.card_prod, Fintype.card_sum, mul_add]
    omega
  have h3 : 1000 * card (MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤ 1000 * (2 * n) * (2 * m) * m ^ 2 := by
    have := core_arithmetic_le_lem_870 (MatrixLinearNs1324 := MatrixLinearNs1324) (coreArithmeticDef_770 := coreArithmeticDef_770) (CoreArithmeticNs428 := CoreArithmeticNs428) (PolynomialRingsNs1906 := PolynomialRingsNs1906) (l := l)
    gcongr <;> omega
  rw [← hn, ← hm]
  calc _ ≤ n * (2 * m ^ 3) + (n * m ^ 3 + 1000 * (2 * n) * (2 * m) * m ^ 2) := add_le_add h1 (add_le_add h2 h3)
    _ = 4003 * (n * m ^ 3) := by ring
    _ ≤ 10 ^ 6 * (n * m ^ 3) := Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := by ring

lemma core_arithmetic_eq_lem_23790 [Fintype MatrixLinearNs1324] [Fintype coreArithmeticDef_830] [Fintype coreArithmeticDef_770] [Fintype CoreArithmeticNs428] [Fintype PolynomialRingsNs1906] {R X : Type} {Λ s : ℕ}
    (e : X ≃ MatrixLinearNs1324 × BitHypercube l) {artinGaloisDef_1328 : Option MatrixLinearNs1324 ↪ (Fin Λ → F)} {mvpolyPolyDef_574 : Option coreArithmeticDef_830 ↪ (Fin Λ → F)} (h0 : artinGaloisDef_1328 none = 0)
    (h_deriv_hyp_28 : mvpolyPolyDef_574 none = 0) {artin_galois_le_lem_820 : (R → F) → coreArithmeticDef_770 → CoreArithmeticNs428 → F} {tg : (R → F) → coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)}
    (hF : CoreArithmeticNs2252 s fun κ => coreArithmeticDef_614 artinGaloisDef_1328 mvpolyPolyDef_574 (artin_galois_le_lem_820 κ) (tg κ)) (hΛ : card (MatrixLinearBaseNs (coreArithmeticDef_770 × PolynomialRingsNs1906) MatrixLinearNs1324 l) ≤ 2 ^ Λ) :
    IsTensorLiouvilleEqPred58 (s + 10 ^ 6 * (card coreArithmeticDef_770 * card (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) + card (MatrixLinearNs1324 × BitHypercube l) + 1) * (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ coreArithmeticDef_770 × (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) → F => propIndicator (ConvexMeasureNs718 (artin_galois_le_lem_820 fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p))))) fun k => z (.inr k)) := by
  let := Val.witt_subspace_exists_lem_2
  have key := CoreArithmeticNs2252.use (hF.core_arithmetic_eq_lem_22754 (R := (R ⊕ X) ⊕ coreArithmeticDef_770 × (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l)) fun r => .inl (.inl r))
    (core_arithmetic_prop_lem_1990 artinGaloisDef_1328 .inr (fun o => .inl (.inl (.inr (e.symm o)))) (fun k => .inl (.inr k)) hΛ)
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 key ?_) fun z => core_arithmetic_eq_lem_7614 (core_arithmetic_iff_lem_622 h0 h_deriv_hyp_28 ..).symm
  have := matrix_linear_le_lem_2 (MatrixLinearNs1324 := MatrixLinearNs1324) (coreArithmeticDef_770 := coreArithmeticDef_770) (CoreArithmeticNs428 := CoreArithmeticNs428) (PolynomialRingsNs1906 := PolynomialRingsNs1906) (l := l) Λ
  simp only [Fintype.card_fin]
  rw [add_left_comm]
  exact Nat.add_le_add_left this _

end CoreArithmeticNs1576
end
end PlacedTensorLiouville.PlaquetteModels
