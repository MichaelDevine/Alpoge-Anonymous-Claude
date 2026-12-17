import Proofs.NumberField.NumberFieldMvpolyPolyIff4
import Proofs.NumberField.NumberFieldMvpolyMatrix70

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g h q : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ε : Fin h ≃ Fin g × I) {Ω : I →
    Matrix (Fin g) (Fin g) ℂ}

def matrixComplexDef_35 (Ω : I → Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin h) (Fin h) ℂ :=
  (blockDiagonal Ω).submatrix ε ε

def aux_decl_374 {R : Type} (i : I) (a : (Fin h → R) × (Fin h → R)) : (Fin g → R) × (Fin g → R) :=
  (fun k => a.1 (ε.symm (k, i)), fun k => a.2 (ε.symm (k, i)))

omit [DecidableEq I] in
private theorem sum_eq_lem_163 {R : Type} [CommRing R] (x y : Fin h → R) :
    x ⬝ᵥ y = ∑ i, (fun k => x (ε.symm (k, i))) ⬝ᵥ fun k => y (ε.symm (k, i)) := by
  simp only [dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type_right]

private theorem eq_of_matrix_lem_621 {R : Type} [CommRing R] (M : I → Matrix (Fin g) (Fin g) R)
    (x : Fin h →
    R) (i : I) :
    (fun k => ((blockDiagonal M).submatrix ε ε *ᵥ x) (ε.symm (k, i))) = M i *ᵥ fun k =>
      x (ε.symm (k, i)) := by
  funext k
  simp only [mulVec, dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type]
  simp [blockDiagonal_apply]

omit [Fintype I] [DecidableEq I] in
private theorem aux_eq_lem_1065 {R : Type} (x : I → (Fin g → R) × (Fin g → R)) :
    ∃ a, ∀ i, aux_decl_374 ε i a = x i :=
  ⟨(fun j => (x (ε j).2).1 (ε j).1, fun j => (x (ε j).2).2 (ε j).1), fun i => by simp [aux_decl_374]⟩

omit [Fintype I] [DecidableEq I] in
private theorem aux_iff_lem_298 (a : auxDef_12653 (Fin h)) :
    a ∈ auxDef_6338 (Fin h) ↔ ∀ i, aux_decl_374 ε i a ∈ auxDef_6338 (Fin g) := by
  simp only [auxDef_6338, aux_decl_374, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ,
    forall_const]
  exact ⟨fun H i => ⟨fun k => H.1 _, fun k => H.2 _⟩, fun H =>
    ⟨fun j => by simpa using (H (ε j).2).1 (ε j).1, fun j => by simpa using (H (ε j).2).2 (ε j).1⟩⟩

theorem aux_lem_24725 (h_step_54887 : ∀ i, AuxNs628 (Ω i)) :
    AuxNs628 (matrixComplexDef_35 ε Ω) := by
  have hs : (matrixComplexDef_35 ε Ω).IsSymm := by
    refine IsSymm.submatrix ?_ ε
    rw [IsSymm, blockDiagonal_transpose]
    exact congrArg _ (funext fun i => (h_step_54887 i).1)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k => by
    simp [hs.apply j k]) fun x hx => ?_⟩
  have e : (matrixComplexDef_35 ε Ω).map Complex.im = (blockDiagonal fun i =>
    (Ω i).map Complex.im).submatrix ε ε := by
    rw [matrixComplexDef_35, ← submatrix_map, blockDiagonal_map _ _ Complex.zero_im]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  rw [e, sum_eq_lem_163 ε]
  simp only [eq_of_matrix_lem_621]
  refine Finset.sum_pos' (fun i _ => (h_step_54887 i).2.posSemidef.dotProduct_mulVec_nonneg fun k =>
    x (ε.symm (k, i)))
    ⟨(ε j).2, Finset.mem_univ _, (h_step_54887 _).2.dotProduct_mulVec_pos (x := fun k =>
      x (ε.symm (k, (ε j).2))) fun h0 => hj ?_⟩
  simpa using congrFun h0 (ε j).1

omit [DecidableEq I] in
theorem sum_eq_lem_785 (a b : auxDef_12653 (Fin h)) :
    auxDef_2073 a b = ∑ i, auxDef_2073 (aux_decl_374 ε i a) (aux_decl_374 ε i b) := by
  simp only [auxDef_2073, sum_eq_lem_163 ε a.1, sum_eq_lem_163 ε a.2,
    Finset.sum_sub_distrib, aux_decl_374]

omit [DecidableEq I] in
private theorem sum_eq_lem_16 (a b : auxDef_5114 (Fin h)) :
    auxDef_850 a b = ∑ i, auxDef_850 (aux_decl_374 ε i a) (aux_decl_374 ε i b) := by
  simp only [auxDef_850, sum_eq_lem_163 ε a.1, sum_eq_lem_163 ε a.2,
    Finset.sum_sub_distrib, aux_decl_374]

omit [DecidableEq I] in
private theorem sum_prod_eq_of_complex_lem_4 (t : I → ℂ) : complexExpDef_7 (∑ i, t i) = ∏ i, complexExpDef_7 (t i) := by
  simp only [complexExpDef_7, Finset.mul_sum, Complex.exp_sum]

omit [Fintype I] [DecidableEq I] in
theorem aux_eq_lem_14074 :
    ∃ Q : auxDef_12653 (Fin h) ⧸ auxDef_6338 (Fin h) ≃+ (I →
    auxDef_12653 (Fin g) ⧸ auxDef_6338 (Fin g)),
    ∀ (a : auxDef_12653 (Fin h)) i, Q a i = (aux_decl_374 ε i a : auxDef_12653 (Fin g)) := by
  let φ : auxDef_12653 (Fin h) →+ (I → auxDef_12653 (Fin g) ⧸ auxDef_6338 (Fin g)) :=
    AddMonoidHom.mk' (fun a i => (aux_decl_374 ε i a : auxDef_12653 (Fin g))) fun a b => rfl
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := aux_eq_lem_1065 ε fun i => (y i).out
    exact ⟨a, funext fun i => (congrArg _ (ha i)).trans (y i).out_eq⟩
  have hk : auxDef_6338 (Fin h) = φ.ker := AddSubgroup.ext fun a => by
    rw [aux_iff_lem_298 ε, AddMonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i => (QuotientAddGroup.eq_zero_iff _).symm
  exact ⟨QuotientAddGroup.liftEquiv _ hφ hk, fun a i => rfl⟩

theorem prod_lem_97 {F : I → auxDef_5114 (Fin g) → ℂ} (hF : ∀ i,
    AuxNs3529 (Ω i) (auxDef_6338 _) q (F i)) :
    AuxNs3529 (matrixComplexDef_35 ε Ω) (auxDef_6338 _) q fun x => ∏ i, F i (aux_decl_374 ε i x) := by
  choose f hf e using fun i => (hF i).1
  have hp (a : auxDef_5114 (Fin h)) (i : I) :
      (fun k => matrixComplexDef_131 (matrixComplexDef_35 ε Ω) a (ε.symm (k, i))) = matrixComplexDef_131 (Ω i)
        (aux_decl_374 ε i a) :=
    congrArg (· + complexDef_592 (aux_decl_374 ε i a).2) (eq_of_matrix_lem_621 ε Ω
      (complexDef_592 a.1) i)
  refine ⟨⟨fun z => ∏ i, f i fun k => z (ε.symm (k, i)), ?_, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · have hd (i : I) : Differentiable ℂ fun z : Fin h → ℂ => f i fun k => z (ε.symm (k, i)) := by
      have := hf i
      fun_prop
    exact fun z => (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e, hp, sum_eq_lem_163 ε (complexDef_592 a.1), Finset.mul_sum, sum_prod_eq_of_complex_lem_4,
      Finset.prod_mul_distrib]
    rfl
  · simp only [aux_decl_655, sum_eq_lem_16 ε, Complex.ofReal_sum, Finset.mul_sum,
      sum_prod_eq_of_complex_lem_4, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun ((hF i).2 _ ((aux_iff_lem_298 ε l).1 hl i))
      (aux_decl_374 ε i a)

omit [DecidableEq I] in
theorem prod_ne_zero_of_complex_lem_2 {F : I → auxDef_5114 (Fin g) → ℂ} (hF : ∀ i, F i ≠ 0) :
    (fun x : auxDef_5114 (Fin h) => ∏ i, F i (aux_decl_374 ε i x)) ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (hF i)
  obtain ⟨a, ha⟩ := aux_eq_lem_1065 ε x
  exact Function.ne_iff.2 ⟨a, Finset.prod_ne_zero_iff.2 fun i _ => by rw [ha]; exact hx i⟩

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326
namespace AuxNs4304

def AuxNs2451 (g d t : ℕ) : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] (A : SchemeStruct7 K), Module.finrank ℚ K ≤ d →
  auxDef_10826 A ≤ g → {P : AuxNs3789 A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ t ∧
    {P : algHomDef_172 A | IsOfFinAddOrder P ∧ ∀ s : auxDef_1946 K, s • P = P}.encard ≤ t

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open CategoryTheory AlgebraicGeometry

variable {g k c : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem aux_le_lem_10305 (X : AuxNs3983 g k Γ) (c₀ : c ≠ 0)
    {S T : Set (auxDef_12653 (Fin g) ⧸ X.lattice)}
    (h : ∀ y ∈ S, c • y ∈ T) : S.encard ≤ T.encard * ((c * k) ^ g * (c * k) ^ g : ℕ) := by
  have n₀ : (0 : ℤ) < (c * k : ℕ) := Nat.cast_pos.2 (mul_ne_zero c₀ X.ne_zero).bot_lt
  have aux_sym_2280 : ∀ y : auxDef_12653 (Fin g) ⧸ X.lattice, c • y = 0 → ∃ b : auxDef_246 (Fin g) (c * k),
    y = (k • auxDef_8180 b : auxDef_12653 (Fin g)) := by
    intro y hy
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨l, hl⟩ :=
      aux_iff_lem_1842.1 (X.le ((QuotientAddGroup.eq_zero_iff (c • a)).1 hy))
    let r (z : ℤ) : Fin (c * k) :=
      ⟨(z % (c * k : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ n₀.ne')).2
      (Int.emod_lt_of_pos _ n₀)⟩
    have hr : ∀ (x : ℚ) (z : ℤ), c • x = z →
        x - k • ((r z : ℕ) / (c * k : ℕ) : ℚ) = k • ((z / (c * k : ℕ) : ℤ) : ℚ) := fun x z e => by
      have e₁ : ((r z : ℕ) : ℚ) = z - (c * k : ℕ) * (z / (c * k : ℕ) : ℤ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ n₀.ne'), Int.emod_def]
        push_cast
        rfl
      have c₁ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c₀
      have k₁ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 X.ne_zero
      rw [e₁, ← e, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul (α := ℚ)]
      field_simp
      ring
    refine ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
    convert X.exponent _ (aux_iff_lem_1842.2 ⟨(fun i => l.1 i / (c * k : ℕ),
      fun i => l.2 i / (c * k : ℕ)), rfl⟩) using 1
    exact Prod.ext (funext fun i => hr _ _ (congrFun (congrArg Prod.fst hl) i))
      (funext fun i => hr _ _ (congrFun (congrArg Prod.snd hl) i))
  let f (x : (auxDef_12653 (Fin g) ⧸ X.lattice) × auxDef_246 (Fin g) (c * k)) :
    auxDef_12653 (Fin g) ⧸ X.lattice :=
    Function.invFun (c • ·) x.1 + (k • auxDef_8180 x.2 : auxDef_12653 (Fin g))
  refine (Set.encard_le_encard (t := f '' T ×ˢ Set.univ) fun y hy =>
    ?_).trans ((Set.encard_image_le _ _).trans_eq ?_)
  · obtain ⟨b, hb⟩ := aux_sym_2280 (y - Function.invFun (c • ·) (c • y)) (by
      rw [smul_sub, show c • Function.invFun (c • ·) (c • y) = c • y from Function.invFun_eq ⟨y,
        rfl⟩, sub_self])
    exact ⟨(c • y, b), ⟨h y hy, trivial⟩, (sub_eq_iff_eq_add'.1 hb).symm⟩
  · simp [Set.encard_prod]

def aux_sym_188 (c B : ℕ → ℕ) (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * x.1 * c (G + x.1),
    x.2 * (B (G + x.1) + (c (G + x.1) * x.1) ^ G * (c (G + x.1) * x.1) ^ G + 1))

private theorem aux_lem_32676 (c B : ℕ → ℕ) (G j : ℕ) (x : ℕ × ℕ) :
    x.2 ≤ ((aux_sym_188 c B G)^[j] x).2 := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (ih (aux_sym_188 c B G x))

private theorem computable_lem_477 {c B : ℕ → ℕ} (hc : Computable c) (hB : Computable B) :
    Computable fun G => ((aux_sym_188 c B G)^[G + 1] (1, 1)).2 :=
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := ComputableListNs.computable_lem_663 .snd
  have a : Computable fun x : ℕ × ℕ × ℕ => c (x.1 + x.2.1) :=
    hc.comp (ComputableListNs.computable_lem_674 .fst k)
  have b : Computable fun x : ℕ × ℕ × ℕ => B (x.1 + x.2.1) :=
    hB.comp (ComputableListNs.computable_lem_674 .fst k)
  have p : Computable fun x : ℕ × ℕ × ℕ => (c (x.1 + x.2.1) * x.2.1) ^ x.1 :=
    ComputableListNs.computable_lem_321 (ComputableListNs.computable_lem_804 a k) .fst
  ComputableListNs.computable_lem_32 (ComputableListNs.computable_lem_852 (h := aux_sym_188 c B)
    ((ComputableListNs.computable_lem_804 (ComputableListNs.computable_lem_804 k k) a).pair
      (ComputableListNs.computable_lem_804 (ComputableListNs.computable_lem_32 .snd)
      (ComputableListNs.computable_lem_674 (ComputableListNs.computable_lem_674 b
      (ComputableListNs.computable_lem_804 p p)) (.const 1)))) .succ (.const _))

theorem aux_le_lem_3831 (restrict : auxDef_6425) {c B : ℕ → ℕ} (c₀ : ∀ t, c t ≠ 0)
    (h : ∀ t g k (X : AuxNs3983 g k ⊤), g + k ≤ t → X.aux_decl_66.encard ≤ B t ∨
      ∃ p, X.MatrixLinearMapComplexStruct2 p (c t) ∧ ∀ y ∈ X.aux_decl_66, ∃ a, c t • y = (p a : auxDef_12653 (Fin g)))
    (G j a : ℕ) (X : AuxNs3983 g k ⊤) (hG : g ≤ G) (hj : g < j) :
    a * X.aux_decl_66.encard ≤ ((aux_sym_188 c B G)^[j] (k, a)).2 := by
  induction j generalizing g k a with
  | zero => omega
  | succ j ih =>
    rcases h (G + k) g k X (by omega) with b | ⟨p, hp, inside⟩
    · refine (mul_le_mul_right b _).trans ?_
      rw [← Nat.cast_mul, Nat.cast_le]
      exact (Nat.mul_le_mul_left _ (le_add_right le_self_add)).trans (aux_lem_32676 c B G j
        (aux_sym_188 c B G (k, a)))
    obtain ⟨g', lt, Y, hY⟩ := restrict g k _ _ X p (c₀ _) hp
    refine le_trans ?_ (ih (aux_sym_188 c B G (k, a)).2 Y (by omega) (by omega))
    refine (mul_le_mul_right ((aux_le_lem_10305 X (c₀ (G + k)) (T := {y ∈ X.aux_decl_66 | ∃ a,
      y = (p a : auxDef_12653 (Fin g))})
      fun y hy => ⟨fun σ => by
        rw [map_nsmul, hy σ], inside y hy⟩).trans (mul_le_mul_left hY _)) _).trans ?_
    rw [mul_comm Y.aux_decl_66.encard, ← mul_assoc, ← Nat.cast_mul]
    refine mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (le_add_right (le_add_left ?_)))) _
    have := (mul_ne_zero (c₀ (G + k)) X.ne_zero).bot_lt
    gcongr

theorem ring_hom_le_lem_5 {K : intermediateFieldDef_13} (A : SchemeStruct7 K) :
    {P : AuxNs3789 A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤
    {P : algHomDef_172 A | IsOfFinAddOrder P ∧ ∀ s : auxDef_1946 K, s • P = P}.encard := by
  refine Set.encard_le_encard_of_injOn (f := AuxNs3789.ringHomDef_94 A (algebraMap K aux_sym_7787) rfl)
    (fun P hP => ⟨AddMonoidHom.isOfFinAddOrder _ hP, fun s =>
      AuxNs3789.ext ?_⟩) fun P _ Q _ e => AuxNs3789.ext ?_
  · change schemeRingHomDef_6 (s.1 : aux_sym_7787 →+* aux_sym_7787) ≫ schemeRingHomDef_6 (algebraMap K aux_sym_7787) ≫ P.schemeRingHomDef =
      schemeRingHomDef_6 (algebraMap K aux_sym_7787) ≫ P.schemeRingHomDef
    rw [← Category.assoc, schemeRingHomDef_6, schemeRingHomDef_6, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ring_hom_alg_hom_eq_lem]
  · have : Flat (schemeRingHomDef_6 (algebraMap K aux_sym_7787)) :=
      Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
    have : Surjective (schemeRingHomDef_6 (algebraMap K aux_sym_7787)) := ⟨Function.surjective_to_subsingleton _⟩
    have := Flat.epi_of_flat_of_surjective (schemeRingHomDef_6 (algebraMap K aux_sym_7787))
    exact (cancel_epi (schemeRingHomDef_6 (algebraMap K aux_sym_7787))).1 (congrArg AuxNs3789.schemeRingHomDef e)

theorem computable_exists_lem_2 (start : numberFieldFinrankComputableDef_8) (induced : auxDef_7100) (zero : auxDef_6928)
    (restrict : auxDef_6425) {r B : ℕ → ℕ} (dense : ∀ t, r t ≠ 0 ∧ Even (r t) ∧
      ∀ g k (X : AuxNs3983 g k ⊤), g + k ≤ t → X.AuxNs6579 (r t) → X.aux_decl_66.encard ≤ B t) :
    ∃ t : ℕ → ℕ → ℕ, (Computable r ∧ Computable B → Computable₂ t) ∧ ∀ g d,
      AuxNs2451 g d (t g d) := by
  obtain ⟨D, hD, start⟩ := start
  obtain ⟨H, hH, zero⟩ := zero
  obtain ⟨T, hT, bound⟩ : ∃ T : ℕ → ℕ, (Computable r ∧ Computable B → Computable T) ∧
      ∀ G g (X : AuxNs3983 g 1 ⊤), g ≤ G → X.aux_decl_66.encard ≤ T G := by
    refine ⟨_, fun hc => computable_lem_477 (c := fun t => (H (t + r t)).factorial)
      (ComputableListNs.computable_lem_802 (hH.comp (ComputableListNs.computable_lem_674 .id hc.1)))
        hc.2, fun G g X hg => ?_⟩
    refine le_trans (by
      simp) (aux_le_lem_3831 restrict (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => ?_)
      G (G + 1) 1 X hg (by omega))
    exact (em _).imp ((dense t).2.2 g k X ht) (zero g k _ _ _ X (by
      omega) (dense t).1 (dense t).2.1)
  refine ⟨fun g d => T (8 * g * D (g + d)), fun hc => (hT hc).comp
    (ComputableListNs.computable_lem_804 (ComputableListNs.computable_lem_804 (.const 8) .fst)
      (hD.comp (ComputableListNs.computable_lem_674 .fst .snd))), fun g d K _ A hK hA => ?_⟩
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := start (g + d) K A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := induced _ Γ X i₀
  have k := hX.trans (hY.trans (bound (8 * g * D (g + d)) _ Y (by gcongr)))
  exact ⟨(ring_hom_le_lem_5 A).trans k, k⟩

end AuxNs4304

end
