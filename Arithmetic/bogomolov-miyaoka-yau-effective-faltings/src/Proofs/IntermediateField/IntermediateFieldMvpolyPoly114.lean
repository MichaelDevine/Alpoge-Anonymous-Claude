import Proofs.MvPolynomial.MvpolyPolySubmodule32
noncomputable section
namespace aux_sym_5167.aux_sym_7037
namespace AuxNs3199
open MvPolynomial V.aux_sym_956 AuxNs5782

theorem of_complex_list_lem_5 (E : List AuxNs44) (x x' : ℕ → ℂ) (h : aux_sym_7859 x x') (hs : auxDef_258 E x) : auxDef_258 E x' := by
  obtain ⟨y, hy⟩ := hs
  let f : MvPolynomial ℕ ℤ →+* ℂ := (aeval (R := ℤ) x).toRingHom
  let f' : MvPolynomial ℕ ℤ →+* ℂ := (aeval (R := ℤ) x').toRingHom
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let φ₁ : MvPolynomial ℕ ℤ ⧸ RingHom.ker f →+* ℂ := RingHom.kerLift f
  have hφ₁ : Function.Injective φ₁ := RingHom.kerLift_injective f
  let φ₂ : MvPolynomial ℕ ℤ ⧸ RingHom.ker f →+* ℂ :=
    Ideal.Quotient.lift (RingHom.ker f) f' fun a ha => (h a).mp ha
  have hφ₂ : Function.Injective φ₂ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk] at hd
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h a).mpr hd)
  let ι₁ : FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) →+* ℂ := IsFractionRing.lift hφ₁
  let ι₂ : FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) →+* ℂ := IsFractionRing.lift hφ₂
  let a : ℕ → FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) := fun j =>
    algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker f) (X j))
  have e₁ : ∀ j, ι₁ (a j) = x j := fun j => by
    simp only [ι₁, a, IsFractionRing.lift_algebraMap, φ₁, RingHom.kerLift_mk, f]; simp
  have e₂ : ∀ j, ι₂ (a j) = x' j := fun j => by
    simp only [ι₂, a, IsFractionRing.lift_algebraMap, φ₂, Ideal.Quotient.lift_mk, f']; simp
  obtain ⟨y', hy', -⟩ := transfer ι₁ ι₂ a E y (by simpa only [e₁, aux_lem_23003] using hy)
  exact ⟨y', by simpa only [e₂, aux_lem_23003] using hy'⟩

theorem intermediate_field_eq_zero_of_complex_list_lem (E : List AuxNs44) (x : ℕ → ℂ) (hs : auxDef_258 E x) : ∃ y, (∀ c ∈ E, c.val (aux_sym_4646 x y) = 0) ∧
    ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i) := by
  obtain ⟨y, hy⟩ := hs
  let a : ℕ → IntermediateField.adjoin ℚ (Set.range x) := fun j =>
    ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  have e : ∀ j, algebraMap (IntermediateField.adjoin ℚ (Set.range x)) ℂ (a j) = x j := fun _ => rfl
  obtain ⟨y', hy', halg⟩ := transfer (algebraMap _ ℂ) (algebraMap _ ℂ) a E y
    (by simpa only [e, aux_lem_23003] using hy)
  refine ⟨y', by simpa only [e, aux_lem_23003] using hy', fun i => ?_⟩
  obtain ⟨p, hp, hp0⟩ := halg i
  exact ⟨p, hp, by rwa [Polynomial.aeval_def]⟩

def aux_sym_76 : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some n

def aux_sym_131 (p : MvPolynomial ℕ ℤ) : Polynomial (MvPolynomial ℕ ℤ) := optionEquivLeft ℤ ℕ (rename aux_sym_76 p)

theorem aeval_eval_eq_of_mvpoly_lem_24 {S : Type} [CommRing S] (t : S) (x : ℕ → S) (p : MvPolynomial ℕ ℤ) :
    (aux_sym_131 p).eval₂ (aeval (R := ℤ) x).toRingHom t = aeval (aux_decl_83 t x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aux_sym_131, rename_C, optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [aux_sym_131] at *; rw [map_add, map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p n hp =>
    simp only [aux_sym_131] at *
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp, map_mul, rename_X]
    cases n with
    | zero => simp [aux_sym_76, optionEquivLeft_X_none, aux_decl_83]
    | succ n => simp [aux_sym_76, optionEquivLeft_X_some, aux_decl_83]

def aux_sym_8060 (x : ℕ → ℂ) (j : ℕ) : IntermediateField.adjoin ℚ (Set.range x) :=
  ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩

theorem intermediate_field_complex_eq_of_mvpoly_lem_2 (x : ℕ → ℂ) (r : MvPolynomial ℕ ℤ) : ((aeval (aux_sym_8060 x) r : IntermediateField.adjoin ℚ (Set.range x)) : ℂ) = aeval x r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, IntermediateField.coe_mul, hp, aeval_X, aux_sym_8060]

theorem poly_aeval_eq_of_mvpoly_lem_21 (x : ℕ → ℂ) (t : ℂ) (p : MvPolynomial ℕ ℤ) :
    Polynomial.aeval t ((aux_sym_131 p).map (aeval (R := ℤ) (aux_sym_8060 x)).toRingHom) = aeval (aux_decl_83 t x) p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← aeval_eval_eq_of_mvpoly_lem_24]
  congr 1
  ext r <;> simp [aux_sym_8060]

theorem aux_iff_lem_780 (x : ℕ → ℂ) (t : ℂ) (ht : Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t)
    (p : MvPolynomial ℕ ℤ) : aeval (aux_decl_83 t x) p = 0 ↔ ∀ k, aeval x ((aux_sym_131 p).coeff k) = 0 := by
  rw [← poly_aeval_eq_of_mvpoly_lem_21]
  constructor
  · intro h k
    have h0 := transcendental_iff.mp ht _ h
    have h1 := congrArg (fun q => ((q.coeff k : IntermediateField.adjoin ℚ (Set.range x)) : ℂ)) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, intermediate_field_complex_eq_of_mvpoly_lem_2,
      ZeroMemClass.coe_zero] at h1
    exact h1
  · intro h
    have h0 : (aux_sym_131 p).map (aeval (R := ℤ) (aux_sym_8060 x)).toRingHom = 0 := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      apply Subtype.ext
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, intermediate_field_complex_eq_of_mvpoly_lem_2, ZeroMemClass.coe_zero]
      exact h k
    rw [h0, map_zero]

theorem of_intermediate_field_complex_lem_15 (x x' : ℕ → ℂ) (t t' : ℂ) (h : aux_sym_7859 x x')
    (ht : Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t)
    (ht' : Transcendental (IntermediateField.adjoin ℚ (Set.range x')) t') : aux_sym_7859 (aux_decl_83 t x) (aux_decl_83 t' x') := by
  intro p
  rw [aux_iff_lem_780 x t ht, aux_iff_lem_780 x' t' ht']
  exact forall_congr' fun k => h _

end AuxNs3199
end aux_sym_5167.aux_sym_7037
