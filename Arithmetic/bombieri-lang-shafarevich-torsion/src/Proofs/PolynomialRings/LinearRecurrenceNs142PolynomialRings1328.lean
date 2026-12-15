import Proofs.PolynomialRings.LinearRecurrenceNs142MvpolyPolyStruct30

namespace LinearRecurrenceNs142

open LinearRecurrenceNs142.K MvPolynomial

theorem polynomial_rings_prop_lem_1328 {ι : Type} {f g : LinearRecurrenceNs8}
    (hf : PolynomialRingsNs30 (fun _ _ _ x => x none = f.eval fun i => x (some i) : LinearRecurrenceNs142.K.MatrixLinearNs100 ℤ (Option ℕ)))
    (hg : PolynomialRingsNs30 (fun _ _ _ x => x none = g.eval fun i => x (some i) : LinearRecurrenceNs142.K.MatrixLinearNs100 ℤ (Option ℕ))) (s : ℕ → ι)
    {Q : ∀ (Ω : Type) [Field Ω], (ι → Ω) → Ω → Ω → Prop}
    (hQ : PolynomialRingsNs30 (fun Ω _ _ x => Q Ω (fun i => x (.inl i)) (x (.inr true)) (x (.inr false)) :
      LinearRecurrenceNs142.K.MatrixLinearNs100 ℤ (ι ⊕ Bool))) :
    PolynomialRingsNs30 (fun Ω _ _ x => Q Ω x (f.eval fun i => x (s i)) (g.eval fun i => x (s i)) : LinearRecurrenceNs142.K.MatrixLinearNs100 ℤ ι) :=
  (PolynomialRingsNs30.ex (P := fun Ω _ _ x (y : Bool → Ω) => (y true = f.eval fun i => x (s i)) ∧
      (y false = g.eval fun i => x (s i)) ∧ Q Ω x (y true) (y false))
    ((hf.tensor_liouville_eq_of_matrix_lem fun o => o.elim (.inr true) fun i => .inl (s i)).core_arithmetic_eq_lem_264
      ((hg.tensor_liouville_eq_of_matrix_lem fun o => o.elim (.inr false) fun i => .inl (s i)).core_arithmetic_eq_lem_264 hQ))).congr
    fun _ _ _ _ _ => ⟨fun ⟨_, a, b, c⟩ => a ▸ b ▸ c, fun c => ⟨fun t => cond t _ _, rfl, rfl, c⟩⟩

theorem polynomial_rings_eq_lem_860 (t : LinearRecurrenceNs8) :
    PolynomialRingsNs30 (fun _ _ _ x => x none = t.eval fun i => x (some i) : LinearRecurrenceNs142.K.MatrixLinearNs100 ℤ (Option ℕ)) := by
  induction t with
  | var i => exact (PolynomialRingsNs30.eq (X none) (X (some i))).congr fun _ _ _ _ _ => by simp [LinearRecurrenceNs8.eval]
  | nat n => exact (PolynomialRingsNs30.eq (X none) n).congr fun _ _ _ _ _ => by simp [LinearRecurrenceNs8.eval]
  | add a b ha hb =>
    exact polynomial_rings_prop_lem_1328 ha hb some (Q := fun _ _ x y z => x none = y + z)
      ((PolynomialRingsNs30.eq (X (.inl none)) (X (.inr true) + X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | mul a b ha hb =>
    exact polynomial_rings_prop_lem_1328 ha hb some (Q := fun _ _ x y z => x none = y * z)
      ((PolynomialRingsNs30.eq (X (.inl none)) (X (.inr true) * X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | neg a ha =>
    exact polynomial_rings_prop_lem_1328 ha ha some (Q := fun _ _ x y _ => x none = -y)
      ((PolynomialRingsNs30.eq (X (.inl none)) (-X (.inr true))).congr fun _ _ _ _ _ => by simp)
  | inv a ha =>
    refine polynomial_rings_prop_lem_1328 ha ha some (Q := fun _ _ x y _ => x none = y⁻¹)
      (((PolynomialRingsNs30.eq (X (.inl none) * X (.inr true)) 1).core_arithmetic_eq_lem_128 ((PolynomialRingsNs30.eq (X (.inl none)) 0).core_arithmetic_eq_lem_264
        (PolynomialRingsNs30.eq (X (.inr true)) 0))).congr fun _ _ _ _ x => ?_)
    simp only [eval₂_mul, eval₂_X, eval₂_one, eval₂_zero]
    refine ⟨?_, fun h => ?_⟩
    · rintro (h | ⟨h, k⟩)
      · exact eq_inv_of_mul_eq_one_left h
      · rw [h, k, inv_zero]
    · by_cases k : x (.inr true) = 0 <;> simp [h, k]

theorem abs_eq_lem_470 (φ : LinearRecurrenceNs106) : PolynomialRingsNs30 (fun _ _ _ x => φ.MatrixLinearNs622 ∅ ∅ x : LinearRecurrenceNs142.K.MatrixLinearNs100 ℤ ℕ) := by
  induction φ with
  | eq a b =>
    exact polynomial_rings_prop_lem_1328 (polynomial_rings_eq_lem_860 a) (polynomial_rings_eq_lem_860 b) id (Q := fun _ _ _ y z => y = z)
      ((PolynomialRingsNs30.eq (X (.inr true)) (X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | base a => exact PolynomialRingsNs30.const False
  | int a => exact PolynomialRingsNs30.const False
  | not a ha => exact ha.core_arithmetic_eq_lem_174
  | and a b ha hb => exact ha.core_arithmetic_eq_lem_264 hb
  | ex a ha =>
    refine PolynomialRingsNs30.linear_recurrence_exists_lem_78 (P := fun Ω _ _ x y => a.MatrixLinearNs622 ∅ ∅ fun i => Nat.casesOn (motive := fun _ => Ω) i y x)
      ((ha.tensor_liouville_eq_of_matrix_lem fun i => Nat.casesOn (motive := fun _ => Option ℕ) i none some).congr fun _ _ _ _ x => iff_of_eq ?_)
    congr 1
    funext i
    cases i <;> rfl
  | core_arithmetic_eq_lem_22754 l a ha => exact ha.tensor_liouville_eq_of_matrix_lem fun i => l.getD i 0

section
variable {Ω : Type} [Field Ω] {P O : Set Ω}

theorem polynomial_rings_eq_lem_4880 (n : ℕ) (φ : LinearRecurrenceNs106) (v : ℕ → Ω) :
    (LinearRecurrenceNs106.ex^[n] φ).MatrixLinearNs622 P O v ↔ ∃ w : List Ω, w.length = n ∧ φ.MatrixLinearNs622 P O (matrix_linear_exists_lem_20 w v) := by
  induction n generalizing φ with
  | zero => simp [abelian_heights_eq_lem_232]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [abelian_heights_eq_lem_2944]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [abelian_heights_eq_lem_2944] at hx⟩

def IsPolynomialRingsIffPred24 (φ : LinearRecurrenceNs106) : LinearRecurrenceNs106 := .not (LinearRecurrenceNs106.ex^[φ.tensorLiouvilleDef_16 + 1] φ.not)

theorem polynomial_rings_iff_lem_380 (φ : LinearRecurrenceNs106) (v : ℕ → Ω) : (IsPolynomialRingsIffPred24 φ).MatrixLinearNs622 P O v ↔ ∀ w, φ.MatrixLinearNs622 P O w := by
  rw [IsPolynomialRingsIffPred24, LinearRecurrenceNs106.MatrixLinearNs622, polynomial_rings_eq_lem_4880]
  refine ⟨fun h w => by_contra fun k => h ⟨(List.range (φ.tensorLiouvilleDef_16 + 1)).map w, by simp, fun c => k ?_⟩,
    fun h ⟨_, _, k⟩ => k (h _)⟩
  refine (LinearRecurrenceNs84.linear_recurrence_iff_lem_82 φ fun i hi => ?_).1 c
  simp [matrix_linear_exists_lem_20, Nat.lt_succ_of_le hi]

def sumDef_430 (l : List ℕ) : LinearRecurrenceNs8 :=
  l.foldr (fun i s => .add (.mul s (.var 0)) (.var (i + 1))) (.nat 1)

theorem sum_mem_lem_216 (n : ℕ) (x : Ω) (v : ℕ → Ω) : (sumDef_430 (List.range n)).eval (fun i => Nat.casesOn i x v) =
    x ^ n + ∑ i ∈ Finset.range n, v i * x ^ i := by
  suffices ∀ s : LinearRecurrenceNs8, ((List.range n).foldr (fun i s => LinearRecurrenceNs8.add (.mul s (.var 0)) (.var (i + 1))) s).eval
      (fun i => Nat.casesOn i x v) = s.eval (fun i => Nat.casesOn i x v) * x ^ n +
        ∑ i ∈ Finset.range n, v i * x ^ i by simpa [LinearRecurrenceNs8.eval, sumDef_430] using this (.nat 1)
  induction n with
  | zero => simp
  | succ n ih =>
    intro s
    rw [List.range_succ, List.foldr_append, ih, Finset.sum_range_succ]
    simp only [List.foldr, LinearRecurrenceNs8.eval, Nat.rec_zero]
    ring

def IsPolyIffPred2 (n : ℕ) : LinearRecurrenceNs106 := .and (.and (.not (.base (.var 0))) (.not (.int (.var 0))))
  (.ex (.eq (sumDef_430 (List.range (n + 1))) (.nat 0)))

open Polynomial in
theorem sum_iff_lem_36 : (∀ n v, (IsPolyIffPred2 n).MatrixLinearNs622 P O v) ↔ P = ∅ ∧ O = ∅ ∧ IsAlgClosed Ω := by
  have e (n) (v : ℕ → Ω) : (IsPolyIffPred2 n).MatrixLinearNs622 P O v ↔ (v 0 ∉ P ∧ v 0 ∉ O) ∧
      ∃ x, x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), v i * x ^ i = 0 :=
    and_congr_right' (exists_congr fun x => by rw [← sum_mem_lem_216, ← Nat.cast_zero (R := Ω)]; rfl)
  simp only [e]
  refine ⟨fun h => ⟨Set.eq_empty_of_forall_notMem fun x => (h 0 fun _ => x).1.1,
    Set.eq_empty_of_forall_notMem fun x => (h 0 fun _ => x).1.2,
    .of_exists_root _ fun p m i => ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero i.natDegree_pos.ne'
    obtain ⟨x, hx⟩ := (h n p.coeff).2
    refine ⟨x, ?_⟩
    rw [m.as_sum, hn]
    simpa [Polynomial.eval_finsetSum] using hx
  · rintro ⟨rfl, rfl, _⟩ n v
    refine ⟨⟨id, id⟩, ?_⟩
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), Polynomial.C (v i) * Polynomial.X ^ i) (by
        rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
        · exact_mod_cast n.succ_ne_zero
        · rw [degree_X_pow]
          refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi =>
            (degree_C_mul_X_pow_le _ _).trans_lt ?_)
          exact_mod_cast Finset.mem_range.1 hi)
    exact ⟨x, by simpa [Polynomial.eval_finsetSum] using hx⟩

end

variable {A : Type} [Primcodable A]

theorem polynomial_rings_eq_of_computable_lem {φ : A → LinearRecurrenceNs106} (h : Computable fun a => (φ a).tensorLiouvilleDef_16) :
    REPred fun a => ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (v : ℕ → Ω), (φ a).MatrixLinearNs622 ∅ ∅ v := by
  have h1 : Computable fun x : ℕ × ℕ => (sumDef_430 (List.range (x.2 + 1))).tensorLiouvilleDef_16 :=
    (LinearRecurrenceNatNs8.foldr (f := fun x : ℕ × ℕ => List.range (x.2 + 1)) (by fun_prop)
      (h := fun _ i s => Nat.pair 2 (Nat.pair (Nat.pair 3 (Nat.pair s (Nat.pair 0 0)))
        (Nat.pair 0 (i + 1)))) (s := fun _ => Nat.pair 1 1) (by fun_prop) (by fun_prop)).of_eq
      fun x => by
        rw [sumDef_430]
        induction List.range (x.2 + 1) with
        | nil => rfl
        | cons b l ih => rw [List.foldr_cons, ih]; rfl
  have h2 : Computable fun x : ℕ × ℕ => (IsPolyIffPred2 x.2).tensorLiouvilleDef_16 :=
    LinearRecurrenceNatNs8.computable_eq_lem_40 (.const 4) (LinearRecurrenceNatNs8.computable_eq_lem_40 (.const _) (LinearRecurrenceNatNs8.computable_eq_lem_40 (.const 5)
      (LinearRecurrenceNatNs8.computable_eq_lem_40 (.const 0) (LinearRecurrenceNatNs8.computable_eq_lem_40 h1 (.const _)))))
  have h3 : Computable fun a => (IsPolynomialRingsIffPred24 (φ a)).tensorLiouvilleDef_16 :=
    LinearRecurrenceNatNs8.computable_eq_lem_40 (.const 3) ((LinearRecurrenceNatNs8.iterate (h := fun _ c => Nat.pair 5 c)
      (LinearRecurrenceNatNs8.computable_eq_lem_40 (.const 5) Computable.snd) (LinearRecurrenceNatNs8.add h (.const 1)) (LinearRecurrenceNatNs8.computable_eq_lem_40 (.const 3) h)).of_eq
        fun a => by
          induction (φ a).tensorLiouvilleDef_16 + 1 with
          | zero => rfl
          | succ n ih => simp only [Function.iterate_succ_apply', ih, LinearRecurrenceNs106.tensorLiouvilleDef_16])
  refine (ArtinGaloisNs1542.linear_recurrence_eq_of_computable_lem_44 (linear_recurrence_eq_of_computable_lem_10 h2) ((Computable.const 0).pair h3)).of_eq fun a =>
    ⟨?_, fun k => ⟨_, rfl, fun Ω _ P O m => ?_⟩⟩
  · rintro ⟨ψ, e, k⟩ Ω _ _
    rw [inj_iff_lem_28 e] at k
    exact (polynomial_rings_iff_lem_380 _ _).1 (k Ω ∅ ∅ (sum_iff_lem_36.2 ⟨rfl, rfl, ‹_›⟩))
  · obtain ⟨rfl, rfl, _⟩ := sum_iff_lem_36.1 m
    exact (polynomial_rings_iff_lem_380 _ _).2 (k Ω)

theorem IdealMvpolyPolyStruct2 (q : PrimeSpectrum (MvPolynomial ℕ ℤ)) : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω)
    (x : ℕ → Ω), RingHom.ker (eval₂Hom (Int.castRingHom Ω) x) = q.asIdeal := by
  let L := AlgebraicClosure (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal))
  let l : MvPolynomial ℕ ℤ →+* L := ((algebraMap _ L).comp
    (algebraMap _ (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal)))).comp (Ideal.Quotient.mk q.asIdeal)
  refine ⟨L, _, inferInstance, fun i => l (X i), ?_⟩
  rw [show eval₂Hom (Int.castRingHom L) (fun i => l (X i)) = l from
    ringHom_ext (fun a => by simp) fun i => by simp,
    RingHom.ker_comp_of_injective _ (f := (algebraMap _ L).comp _)
      ((algebraMap (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal)) L).injective.comp (IsFractionRing.injective _ _)),
    Ideal.mk_ker]

end LinearRecurrenceNs142
