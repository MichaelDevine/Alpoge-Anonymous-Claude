module
public import Proofs.General.AlgHomOption
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly86
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation33
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationLe5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceNeZero3
public import Proofs.MvPolynomial.MvpolyAlgHomFinset14
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleLe2
public import Proofs.MvPolynomial.MvpolyAlgHomLogEq
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe47

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6077
open NumberField Height Module MvPolynomial aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

private theorem intermediate_field_lem_50 {K τ : Type} [Field K] [CharZero K] {u : τ → K}
    (hu : AlgebraicIndependent ℚ u) {e : ℕ} {x : K} (hx : aux_sym_9536 e u x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range u)) x := by
  obtain ⟨aux_sym_5331, hp0, hpx⟩ := AuxNs32.AuxNs2626.aux_sym_6781 hu hx
  let f : Algebra.adjoin ℚ (Set.range u) →+* IntermediateField.adjoin ℚ (Set.range u) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range u))).toRingHom
  have hf : Function.Injective f := Subalgebra.inclusion_injective _
  refine ⟨aux_sym_5331.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  convert hpx using 2
  exact RingHom.ext fun _ => rfl

private theorem aeval_eq_of_mvpoly_lem_137 {K F σ : Type} [Field K] [Field F] (z : AuxStruct13 K F) (x : σ → K)
    (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℤ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ K) a, eq_intCast (algebraMap ℤ F) a]
    exact ⟨intCast_mem z.A a, z.aux_eq_lem_60 a⟩
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [z.aux_lem_530 hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [z.aux_lem_585 hp.1 (hx i), hp.2]⟩

private theorem aux_sym_9639 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : auxDef_4018 g P T) : auxDef_4018 g' P T := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨h1.trans h, h2, fun b => ?_, fun j => (aux_lem_31905 _ ℤ _ _ _ (P.g j)).1 h (h4 j)⟩
  obtain ⟨H, h_step_8519, h_step_53716, h_step_42719⟩ := h3 b
  exact ⟨H, h_step_8519, (aux_lem_31905 _ ℤ _ _ H H).1 h h_step_53716, h_step_42719⟩

open Classical in
private def aux_sym_4650 {C ι : Type} [Field C] [Fintype ι] (W : ι → C) (b : Fin (Fintype.card ι + 1)) :
    MvPolynomial ι ℤ :=
  (Fin.cons 1 (fun b => if W ((Fintype.equivFin ι).symm b) = 0 then 1 else X ((Fintype.equivFin ι).symm b)) :
    Fin (Fintype.card ι + 1) → MvPolynomial ι ℤ) b

open Classical in
private def AuxNs5998 {C F ι : Type} [Field C] [Field F] [Fintype ι] (W : ι → C) (x : ι → F) :
    Fin (Fintype.card ι + 1) → F :=
  Fin.cons (1 : F) fun b => if W ((Fintype.equivFin ι).symm b) = 0 then 1 else x ((Fintype.equivFin ι).symm b)

private theorem aeval_eq_lem_18 {C F ι : Type} [Field C] [CharZero C] [Field F] [Fintype ι] (W : ι → C)
    (x : ι → F) (b : Fin (Fintype.card ι + 1)) : aeval x (aux_sym_4650 W b) = AuxNs5998 W x b := by
  classical
  induction b using Fin.cases with
  | zero => simp [aux_sym_4650, AuxNs5998]
  | succ b => by_cases h : W ((Fintype.equivFin ι).symm b) = 0 <;> simp [aux_sym_4650, AuxNs5998, h]

private theorem aux_eq_lem_3866 {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C) :
    AuxNs5998 W W = cardDef_55 W := by
  classical
  funext b
  induction b using Fin.cases with
  | zero => simp [AuxNs5998, cardDef_55]
  | succ b => by_cases h : W ((Fintype.equivFin ι).symm b) = 0 <;> simp [AuxNs5998, cardDef_55, auxDef_271, h]

private theorem aeval_eq_of_mvpoly_lem_94 {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C)
    (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) : ((aeval (aux_sym_313 W) Q : gen W) : C) = aeval (cardDef_55 W) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p p' hp hp' => simp [hp, hp']
  | mul_X p i hp => simp [hp, aux_sym_313]

private theorem aeval_eq_of_mvpoly_card_lem_3 {C F ι : Type} [Field C] [CharZero C] [Field F] [Fintype ι] (W : ι → C)
    (x : ι → F) (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) :
    aeval x (bind₁ (aux_sym_4650 W) Q) = aeval (AuxNs5998 W x) Q := by
  rw [aeval_bind₁]
  exact congrArg (fun v => aeval v Q) (funext fun b => aeval_eq_lem_18 W x b)

private theorem aeval_eq_of_mvpoly_card_lem_2 {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C)
    (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) :
    aeval W (bind₁ (aux_sym_4650 W) Q) = ((aeval (aux_sym_313 W) Q : gen W) : C) := by
  rw [aeval_eq_of_mvpoly_card_lem_3, aux_eq_lem_3866, aeval_eq_of_mvpoly_lem_94]

private theorem aux_eq_zero_lem_1601 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [AuxStruct13.val, dif_pos (zero_mem z.A)]
  exact map_zero z.φ

private theorem aux_sym_3880 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : AuxNs6360 g w x) : AuxNs6360 g' w x := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := hx
  exact ⟨a, b, (aux_lem_31905 _ ℤ _ _ a a).1 h ha, (aux_lem_31905 _ ℤ _ _ b b).1 h hb, aux_sym_989, hab⟩

private theorem aux_lem_10441 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g w x) : aux_sym_9536 g' w x := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_42719⟩ := hx
  exact ⟨H, h_step_8519, (aux_lem_31905 _ ℤ _ _ H H).1 h h_step_53716, h_step_42719⟩

theorem number_field_place_ne_zero_of_derivation_lem {G : ℕ → ℕ} (h_step_48755 : aux_sym_8606 G) (hT : AuxNs210 G) (S : AuxNs1802) (g : ℕ)
    (θ : S.k) (hS : S.AuxNs3915 g θ) (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C]
    [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E) (w : Derivation S.E C C → Fin p → C)
    (hN : 0 < N) (aux_sym_6910 : ∀ i, aux_sym_6190 g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.auxDef_5983 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.aux_sym_42 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (h_step_48534 : ∀ D, AuxNs2099 w D → D = 0) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))))) (hT₀ : T₀.Nonempty)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => aux_sym_104 θ lam y t)
    (aux_sym_2965 : ∀ i, aux_sym_9536 m (fun t : T₀ => aux_sym_104 θ lam y t) (aux_sym_104 θ lam y i)) :
    ∃ h : MvPolynomial (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ, aux_sym_388 (G^[90] m) h ∧
      aeval (aux_sym_104 θ lam y) h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F]
      (x : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F), AuxNs3351 (aux_sym_104 θ lam y) x →
      aeval x h ≠ 0 → ∀ T : Finset (FinitePlace F),
        (∀ v ∉ T, ∃ j, numberFieldPlaceFinsetDef_3 S.ω.Λ v fun l => x (some (.inr (j, l)))) →
        ∑ i, logHeight₁ (x i) ≤ G^[90] m * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
          G^[90] (m + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨-, -, -, hmono, h_step_14142, -⟩ := aux_lem_6251 G h_step_48755
  obtain ⟨hL, -, h_step_42658, -, -, -, -, h_step_8873, h_step_36822⟩ := hT
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS'
  have hθ : IntermediateField.adjoin ℚ {θ} = ⊤ := hD.1
  set W := aux_sym_104 θ lam y with h_step_33335
  have aux_sym_3668 : m + 2 ≤ G m := by
    have h1 : m + 2 ≤ (m + 2) ^ (m + 2) := Nat.le_self_pow (by omega) _
    exact h1.trans (h_step_48755.2 m)
  set m₁ := G m with h_step_1935
  have h_step_33525 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m₁ := by omega
  have h_step_21089 : g ≤ m₁ := by omega
  have hsz₁ : ∀ i, aux_sym_9536 m₁ (fun t : T₀ => W t) (W i) := fun i => by
    obtain ⟨H, h_step_8519, h_step_53716, h_step_42719⟩ := aux_sym_2965 i
    exact ⟨H, h_step_8519, (aux_lem_31905 _ ℤ _ _ H H).1 (by omega) h_step_53716, h_step_42719⟩
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i) :=
    fun i => intermediate_field_lem_50 hind (aux_sym_2965 i)
  obtain ⟨aux_sym_1508, h_step_35907⟩ := aux_lem_11435 W T₀ hind halg
  set P := aux_decl_605 W aux_sym_1508 with h_step_45036
  have h_step_55255 : auxDef_4018 (G m₁) P (auxDef_812 T₀) := of_derivation_finset_lem_3 hL h_step_48755 W T₀ aux_sym_1508 m₁ h_step_33525 hind hsz₁
  set j₀ : Fin N := ⟨0, hN⟩
  obtain ⟨J, h_step_35628, h_step_24572⟩ := aux_lem_8703 S g θ hθ C N p n o y lam w hy h_step_48534 T₀ hT₀ hind halg aux_sym_1508 j₀
  set f : Fin (T₀.card + 1) → P.K := fun s => aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 (J s) with h_step_21895
  obtain ⟨hQf, h_step_275⟩ := of_intermediate_field_derivation_lem_3 hL h_step_48755 S g θ hS hθ C N p n o y lam aux_sym_6910
    (fun j => ⟨(hy j).1, (hy j).2.1, (hy j).2.2.1⟩) m₁ h_step_21089 h_step_33525 T₀ hind hsz₁ aux_sym_1508 h_step_35907 j₀ (J 0) h_step_35628
  obtain ⟨B, h_step_27047, h_step_17621, hB, h_step_15606, h_step_12597⟩ := aux_ne_zero_lem_260 hL h_step_48755 S g θ hS hθ C N p n o y lam w aux_sym_6910 hy m₁ h_step_21089
    h_step_33525 T₀ hind hsz₁ aux_sym_1508 h_step_35907 j₀ J
  set g₂ := G^[20] m₁ with h_step_9245
  set g' := 2 * G g₂ with h_step_36442
  have hle : ∀ i j b, i ≤ j → G^[i] b ≤ G^[j] b := fun i j b hij => hmono i j b b hij le_rfl
  have h_step_35199 : G m₁ ≤ g₂ := hle 1 20 m₁ (by norm_num)
  have h_step_43131 : m₁ ≤ G m₁ := hle 0 1 m₁ (by norm_num)
  have h_step_46606 : g₂ ≤ G g₂ := hle 0 1 g₂ (by norm_num)
  have h_step_2583 : G g₂ ≤ g' := by omega
  have h_step_14443 : g' ≤ G g' := hle 0 1 g' (by norm_num)
  have aux_sym_4939 : ∀ b, 1 ≤ G b := fun b => le_trans (Nat.one_le_pow _ _ (by omega)) (h_step_48755.2 b)
  have h_step_45149 : 2 ≤ g' := by have := aux_sym_4939 g₂; omega
  obtain ⟨pp, q, hpq, h_step_42719⟩ := h_step_8873 g₂ P (auxDef_812 T₀) f (aux_sym_9639 h_step_35199 h_step_55255) h_step_24572 fun i => hQf (J i)
  have h_step_9708 : Fintype.card B ≤ g' := by
    rw [Fintype.card_coe]; exact h_step_17621.trans (h_step_46606.trans h_step_2583)
  obtain ⟨h_step_25993, h_step_29994, h_step_34781⟩ := h_step_36822 g' P (auxDef_812 T₀) B (fun β => β.1)
    (aux_sym_9639 (h_step_35199.trans (h_step_46606.trans h_step_2583)) h_step_55255) h_step_35907 h_step_9708
    (fun β i => aux_sym_3880 (by omega) ((hB β.1 β.2).1 i)) fun β => (hB β.1 β.2).2
  let E : AuxNs1828 := { K := P.K, τ := Fin T₀.card, y := P.x ∘ auxDef_812 T₀, indep := h_step_55255.2.1 }
  set g₃ := G^[4] g' with h_step_42309
  set 𝒢 : Finset P.K := h_step_25993 ∪ h_step_27047 ∪ Finset.univ.image f ∪ {(f 0)⁻¹} with h_step_4968
  have aux_sym_706 : f 0 ≠ 0 := h_step_35628
  have h_step_44751 : Field.AuxNs1384 g₃ E.y 𝒢 := by
    have h_step_38810 : G g' ≤ g₃ := hle 1 4 g' (by norm_num)
    refine ⟨?_, ?_⟩
    · have hc1 : 𝒢.card ≤ ((h_step_25993.card + h_step_27047.card) + (Finset.univ.image f).card) + 1 := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_singleton]
        refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _
      have hi : (Finset.univ.image f).card ≤ T₀.card + 1 := Finset.card_image_le.trans (by simp)
      have h_step_2045 : T₀.card ≤ Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) :=
        Finset.card_le_univ T₀
      have ha : h_step_25993.card ≤ G^[1] g' := h_step_29994.1
      have hb : h_step_27047.card ≤ G^[1] g' := h_step_15606.1.trans (h_step_46606.trans (h_step_2583.trans h_step_14443))
      have hc : (Finset.univ.image f).card ≤ G^[2] g' :=
        hi.trans ((by omega : T₀.card + 1 ≤ g₂).trans (h_step_46606.trans (h_step_2583.trans (h_step_14443.trans (hle 1 2 g' (by norm_num))))))
      have s1 := (h_step_14142 1 g' _ _ ha hb).1
      have s2 := (h_step_14142 2 g' _ _ s1 hc).1
      have h3 : 1 ≤ G^[3] g' := by
        have := aux_sym_4939 (G^[2] g'); rwa [← Function.iterate_succ_apply' G] at this
      have aux_sym_7098 := (h_step_14142 3 g' _ _ s2 h3).1
      exact hc1.trans aux_sym_7098
    · intro t ht
      rw [h_step_4968] at ht
      rcases Finset.mem_union.1 ht with ht | ht
      · rcases Finset.mem_union.1 ht with ht | ht
        · rcases Finset.mem_union.1 ht with ht | ht
          · exact aux_lem_10441 h_step_38810 (h_step_29994.2 t ht)
          · exact aux_lem_10441 ((h_step_46606.trans (h_step_2583.trans h_step_14443)).trans h_step_38810) (h_step_15606.2 t ht)
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
          exact aux_lem_10441 ((h_step_46606.trans (h_step_2583.trans h_step_14443)).trans h_step_38810) (h_step_275 (J s))
      · rw [Finset.mem_singleton.1 ht]
        have h := ((hL.1 E g₂ (f 0) (f 0) (h_step_275 (J 0)) (h_step_275 (J 0))).2.2.2.1)
        exact aux_lem_10441 ((h_step_2583.trans h_step_14443).trans h_step_38810) h
  have aux_sym_9871 : E.AuxStruct302 g₃ P.x := by
    have h_step_17231 : m₁ ≤ g₃ := (hle 0 1 m₁ (by norm_num)).trans (h_step_35199.trans (h_step_46606.trans (h_step_2583.trans
      (hle 0 4 g' (by norm_num)))))
    have aux_sym_7114 : G m₁ ≤ g₃ := h_step_35199.trans (h_step_46606.trans (h_step_2583.trans (hle 0 4 g' (by norm_num))))
    refine ⟨?_, ?_, fun l => aux_lem_10441 aux_sym_7114 (h_step_55255.2.2.1 l)⟩
    · show Fintype.card (Fin T₀.card) ≤ g₃
      rw [Fintype.card_fin]
      exact (Finset.card_le_univ T₀).trans ((by omega : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕
        (Fin N × Fin (S.r + 1)))) ≤ m₁).trans h_step_17231)
    · show Fintype.card (Fin (Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1)) ≤ g₃
      rw [Fintype.card_fin]
      exact (by omega : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1 ≤ m₁).trans h_step_17231
  obtain ⟨h₁, hb₁, h_step_49998, aux_sym_2202⟩ := h_step_42658 E g₃ (Fin (P.M + 1)) P.x 𝒢 aux_sym_9871 P.intermediate_field_fld_3 h_step_44751
  obtain ⟨h_step_24266, hQb, h_step_26107, h_step_43961⟩ := mvpoly_card_ne_zero_lem_7 h_step_48755 (G g') (Fin T₀.card)
  set h' : MvPolynomial (Fin (P.M + 1)) ℤ :=
    h₁ * (if q = 0 then 1 else pp 0) * rename (τ := Fin (P.M + 1)) (auxDef_812 T₀) h_step_24266
    with h_step_21798
  refine ⟨bind₁ (aux_sym_4650 W) h', ?_, ?_, ?_⟩
  ·
    have it : ∀ i j, G^[i] (G^[j] m) = G^[i + j] m := fun i j => (Function.iterate_add_apply G i j m).symm
    have h_step_9867 : g₂ = G^[21] m := it 20 1
    have h_step_13321 : G g₂ = G^[22] m := by rw [h_step_9867, ← Function.iterate_succ_apply' G]
    have h_step_42462 : g' ≤ G^[23] m := by
      have h : G g₂ + G g₂ ≤ G^[23] m := (h_step_14142 22 m (G g₂) (G g₂) h_step_13321.le h_step_13321.le).1
      rw [h_step_36442]; omega
    have h_step_14089 : G g' ≤ G^[24] m := (h_step_14142 23 m g' g' h_step_42462 h_step_42462).2.2.2.2.2
    have h_step_34597 : g₃ ≤ G^[27] m := (hmono 4 4 _ _ le_rfl h_step_42462).trans (it 4 23).le
    have h_step_28180 : G g₃ ≤ G^[28] m := (h_step_14142 27 m g₃ g₃ h_step_34597 h_step_34597).2.2.2.2.2
    have aux_sym_7610 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ G^[24] m :=
      hcard.trans (hle 0 24 m (by norm_num))
    have h_step_12739 : G^[3] (G g' + Fintype.card (Fin T₀.card)) ≤ G^[28] m := by
      have hc : Fintype.card (Fin T₀.card) ≤ G^[24] m := by
        rw [Fintype.card_fin]; exact (Finset.card_le_univ T₀).trans aux_sym_7610
      have := (h_step_14142 24 m _ _ h_step_14089 hc).1
      exact (hmono 3 3 _ _ le_rfl this).trans (it 3 25).le
    have hpp : G g₂ ≤ G^[28] m := h_step_13321.le.trans (hle 22 28 m (by norm_num))
    have hb1 : aux_sym_388 (G^[28] m) h₁ := (aux_lem_31905 _ ℤ _ _ h₁ h₁).1 h_step_28180 hb₁
    have hb2 : aux_sym_388 (G^[28] m) (if q = 0 then 1 else pp 0) := by
      split_ifs
      · have h1 := (aux_lem_31905 (Fin (P.M + 1)) ℤ (G^[28] m) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        simpa using h1
      · exact (aux_lem_31905 _ ℤ _ _ (pp 0) (pp 0)).1 hpp (hpq 0).1
    have h_step_52102 : aux_sym_388 (G^[28] m) (rename (τ := Fin (P.M + 1)) (auxDef_812 T₀) h_step_24266) :=
      (aux_lem_31905 _ _ _ 0 h_step_24266 h_step_24266).2.2.2.2.2.2.2.2.2.1 ((aux_lem_31905 _ ℤ _ _ h_step_24266 h_step_24266).1 h_step_12739 hQb) _
    have aux_sym_8200 : aux_sym_388 (G^[28] m + G^[28] m + G^[28] m) h' :=
      (aux_lem_31905 _ ℤ _ _ _ _).2.2.2.2.2.2.1 ((aux_lem_31905 _ ℤ _ _ _ _).2.2.2.2.2.2.1 hb1 hb2) h_step_52102
    have hcp : ∀ b, aux_sym_388 1 (aux_sym_4650 W b) := by
      intro b
      induction b using Fin.cases with
      | zero =>
        have h1 := (aux_lem_31905 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.2.1 1
          (by norm_num)
        simpa [aux_sym_4650] using h1
      | succ b =>
        simp only [aux_sym_4650, Fin.cons_succ]
        split_ifs
        · have h1 := (aux_lem_31905 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.2.1 1
            (by norm_num)
          simpa using h1
        · exact (aux_lem_31905 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.1 _
    have h_step_18622 := (aux_lem_31905 _ _ _ 1 h' h').2.2.2.2.2.2.2.2.2.2.2.1 aux_sym_8200 (aux_sym_4650 W) hcp
    refine (aux_lem_31905 _ ℤ _ _ (bind₁ (aux_sym_4650 W) h') (bind₁ (aux_sym_4650 W) h')).1 ?_ h_step_18622
    have s1 := (h_step_14142 28 m _ _ le_rfl le_rfl).1
    have s2 := (h_step_14142 29 m _ _ s1 (hle 28 29 m (by norm_num))).1
    have aux_sym_7098 := (h_step_14142 30 m _ _ s2 s2).1
    rw [mul_one]
    exact aux_sym_7098.trans (hle 31 90 m (by norm_num))
  ·
    have hxW : aeval P.x h' ≠ 0 := by
      simp only [h_step_21798, map_mul]
      refine mul_ne_zero (mul_ne_zero h_step_49998 ?_) ?_
      · split_ifs with hq
        · simp
        · rw [← (hpq 0).2]; exact mul_ne_zero hq aux_sym_706
      · exact fun h0 => h_step_43961 (P.x ∘ auxDef_812 T₀) h_step_55255.2.1 ((aeval_rename _ _ _).symm.trans h0)
    exact fun h0 => hxW (Subtype.ext ((aeval_eq_of_mvpoly_card_lem_2 W h').symm.trans h0))
  · intro F _ _ x hx hxh T hTi
    set x' : Fin (P.M + 1) → F := AuxNs5998 W x with h_step_35762
    have hspec : AuxNs3351 P.x x' := fun Q hQ => by
      have h1 : aeval W (bind₁ (aux_sym_4650 W) Q) = 0 :=
        (aeval_eq_of_mvpoly_card_lem_2 W Q).trans (by rw [show (aeval (aux_sym_313 W) Q : gen W) = 0 from hQ]; rfl)
      exact (aeval_eq_of_mvpoly_card_lem_3 W x Q).symm.trans (hx _ h1)
    replace hxh : aeval x' h' ≠ 0 := fun h0 => hxh ((aeval_eq_of_mvpoly_card_lem_3 W x h').trans h0)
    simp only [h_step_21798, map_mul] at hxh
    have h_step_23650 : aeval x' h₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxh)
    have h_step_269 : aeval x' (if q = 0 then 1 else pp 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hxh)
    have h_step_18574 : aeval x' (rename (τ := Fin (P.M + 1)) (auxDef_812 T₀) h_step_24266) ≠ 0 := right_ne_zero_of_mul hxh
    obtain ⟨z, h_step_50332, hzx⟩ := aux_sym_2202 F x' hspec h_step_23650
    have h_step_19002 : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
    have h_step_1400 : (fun i => z.val (P.x i)) = x' := funext fun l => (hzx l).2
    have h_step_833 : ¬ aux_sym_6190 (G g') (x' ∘ auxDef_812 T₀) :=
      h_step_26107 (x' ∘ auxDef_812 T₀) fun h0 => h_step_18574 ((aeval_rename _ _ _).trans h0)
    have h_step_36500 : ∀ e ≤ G g', ¬ aux_sym_6190 e (x' ∘ auxDef_812 T₀) := fun e he ⟨H, h_step_8519, h_step_53716, h_step_42719⟩ =>
      h_step_833 ⟨H, h_step_8519, (aux_lem_31905 _ ℤ _ _ H H).1 he h_step_53716, h_step_42719⟩
    have h_step_36618 : (fun i => z.val (P.x (auxDef_812 T₀ i))) = x' ∘ auxDef_812 T₀ := funext fun i => (hzx _).2
    have h_step_41047 : ¬ aux_sym_6190 (G g') (fun i => z.val (P.x (auxDef_812 T₀ i))) := by
      have e : (fun i => z.val (P.x (auxDef_812 T₀ i))) = x' ∘ auxDef_812 T₀ := funext fun i => (hzx _).2
      rw [e]; exact h_step_833
    have h_step_14300 := (h_step_34781 F z fun t ht => h_step_50332 t (by
      rw [h_step_4968]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))).resolve_left h_step_41047
    have h_step_46705 := (h_step_42719 F x' hspec).resolve_left (h_step_36500 _ (hmono 1 1 _ _ le_rfl (h_step_46606.trans h_step_2583)))
    have hfA : ∀ s, f s ∈ z.A := fun s => h_step_50332 _ (by
      rw [h_step_4968]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ s))))
    have h_step_17869 : f 0 ∈ z.A := hfA 0
    have h_step_9337 : (f 0)⁻¹ ∈ z.A := h_step_50332 _ (by rw [h_step_4968]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have h_step_19741 : z.val (f 0) ≠ 0 := (AuxNs3048.aux_sym_63 z h_step_17869 h_step_9337 aux_sym_706).1
    have hint : ∀ v ∉ T, ∃ j, numberFieldPlaceFinsetDef_3 S.ω.Λ v fun l => z.val (aux_sym_296 S θ lam y j l) := by
      intro v aux_sym_6589
      obtain ⟨j, hj⟩ := hTi v aux_sym_6589
      refine ⟨j, ?_⟩
      convert hj using 2 with l
      by_cases h_step_30850 : W (some (.inr (j, l))) = 0
      · have hp0 : aux_sym_296 S θ lam y j l = 0 := Subtype.ext h_step_30850
        have hx0 := hx (X (some (.inr (j, l)))) (by simpa [aeval_X] using h_step_30850)
        rw [aeval_X] at hx0
        rw [hp0, hx0]
        exact aux_eq_zero_lem_1601 z
      · set b := (Fintype.equivFin (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) (some (.inr (j, l)))).succ
        have hpx : aux_sym_296 S θ lam y j l = aux_sym_313 W b := Subtype.ext (by simp [b, aux_sym_313, cardDef_55, auxDef_271, h_step_30850]; rfl)
        have aux_sym_6589 : z.val (aux_sym_296 S θ lam y j l) = x' b := by rw [hpx]; exact (hzx b).2
        rw [aux_sym_6589]
        simp [h_step_35762, b, AuxNs5998, h_step_30850]
    obtain ⟨a, b, h_step_13707⟩ := h_step_12597 F z (fun t ht => h_step_50332 t (by
      rw [h_step_4968]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))) h_step_19002 ⟨0, h_step_19741⟩ T hint
    have h_step_10912 : logHeight x' ≤ G g₂ * (finrank ℚ F + logHeight fun s : Fin (T₀.card + 1) => aeval x' (pp s)) := h_step_46705
    have h_step_6366 : logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) ≤ logHeight fun s => z.val (f s) := by
      by_cases hq : q = 0
      · have h0 : (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) = 0 := funext fun s =>
          hspec _ (by rw [← (hpq s).2, hq, zero_mul])
        rw [h0, logHeight_zero]
        exact logHeight_nonneg _
      · have hp0 : aeval x' (pp 0) ≠ 0 := by simpa [hq] using h_step_269
        have hrel : ∀ s, aeval x' (pp s) * z.val (f 0) = aeval x' (pp 0) * z.val (f s) := by
          intro s
          have hK : aeval P.x (pp s) * f 0 = aeval P.x (pp 0) * f s := by
            have e1 : q * f s = aeval P.x (pp s) := (hpq s).2
            have e2 : q * f 0 = aeval P.x (pp 0) := (hpq 0).2
            rw [← e1, ← e2, mul_right_comm]
          have h1 := aeval_eq_of_mvpoly_lem_137 z P.x h_step_19002 (pp s)
          have h2 := aeval_eq_of_mvpoly_lem_137 z P.x h_step_19002 (pp 0)
          rw [h_step_1400] at h1 h2
          have h3 := congrArg z.val hK
          rw [z.aux_lem_585 h1.1 h_step_17869, z.aux_lem_585 h2.1 (hfA s), h1.2, h2.2] at h3
          exact h3
        have aux_sym_4595 : (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) =
            (aeval x' (pp 0) / z.val (f 0)) • fun s => z.val (f s) := by
          funext s
          simp only [Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination hrel s
        rw [aux_sym_4595, logHeight_smul_eq_logHeight _ (div_ne_zero hp0 h_step_19741)]
    have h_step_11569 : aux_sym_5267 (fun β : B => z.val ((aux_decl_605 W aux_sym_1508).aux_sym_10671 (β : Fin T₀.card → gen W)))
        (fun β i => z.val ((β : Fin T₀.card → gen W) i)) a b ≤
        1 / ((g' : ℝ) + 1) * logHeight x' + G (g' + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
      have := h_step_14300 a b
      rw [h_step_1400] at this
      exact_mod_cast this
    set Hx := logHeight x'
    set aux_sym_9083 := logHeight fun s => z.val (f s)
    set aux_sym_2504 := aux_sym_5267 (fun β : B => z.val ((aux_decl_605 W aux_sym_1508).aux_sym_10671 (β : Fin T₀.card → gen W)))
        (fun β i => z.val ((β : Fin T₀.card → gen W) i)) a b
    set ST := ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
    set D := 1 + Real.log |(discr F : ℝ)|
    set A : ℝ := ((G g₂ : ℕ) : ℝ) with h_step_53407
    set c1 : ℝ := ((G^[20] (m₁ + finrank ℚ F) : ℕ) : ℝ) with h_step_23910
    set c2 : ℝ := ((G (g' + finrank ℚ F) : ℕ) : ℝ) with h_step_28825
    set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with h_step_14440
    have h_step_13271 : Hx ≤ A * (d + logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s))) := h_step_10912
    have h_step_45526 : logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) ≤ aux_sym_9083 := h_step_6366
    have h_step_39222 : aux_sym_9083 ≤ aux_sym_2504 + ST + c1 := h_step_13707
    have h_step_33215 : aux_sym_2504 ≤ 1 / ((g' : ℝ) + 1) * Hx + c2 * D := h_step_11569
    have h_step_37854 : 0 ≤ A := Nat.cast_nonneg _
    have h_step_39692 : 0 ≤ Hx := logHeight_nonneg _
    have h_step_6527 : 0 ≤ ST := Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
    have hD1 : 1 ≤ D := by
      have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
      linarith [Real.log_nonneg h1]
    have aux_sym_6653 : 0 ≤ d := Nat.cast_nonneg _
    have h_step_25428 : 0 ≤ c1 := Nat.cast_nonneg _
    have h_step_33191 : 0 ≤ c2 := Nat.cast_nonneg _
    have h_step_51362 : (g' : ℝ) = 2 * A := by simp [h_step_36442, A]
    have hAε : A * (1 / ((g' : ℝ) + 1)) ≤ 1 / 2 := by
      rw [h_step_51362, mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have h1 : Hx ≤ A * (d + (1 / ((g' : ℝ) + 1) * Hx + c2 * D + ST + c1)) :=
      h_step_13271.trans (mul_le_mul_of_nonneg_left (by linarith [h_step_45526, h_step_39222, h_step_33215]) h_step_37854)
    have h2 : A * (1 / ((g' : ℝ) + 1) * Hx) ≤ 1 / 2 * Hx := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAε h_step_39692
    have h_step_39941 : Hx ≤ 2 * A * (d + c2 * D + ST + c1) := by
      have : A * (d + (1 / ((g' : ℝ) + 1) * Hx + c2 * D + ST + c1)) =
        A * (1 / ((g' : ℝ) + 1) * Hx) + A * (d + c2 * D + ST + c1) := by ring
      nlinarith
    have h_step_40667 : ∀ i, logHeight₁ (x i) ≤ Hx := by
      intro i
      by_cases h_step_30850 : W i = 0
      · have hx0 := hx (X i) (by simpa [aeval_X] using h_step_30850)
        rw [aeval_X] at hx0
        rw [hx0, logHeight₁_zero]
        exact h_step_39692
      · have h := AuxNs1561.aux_le_lem_2708 (fun b => if W ((Fintype.equivFin _).symm b) = 0 then 1
          else x ((Fintype.equivFin _).symm b)) (Fintype.equivFin _ i)
        simp only [Equiv.symm_apply_apply, h_step_30850, if_false] at h
        exact h
    set K := Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) with h_step_23840
    have hsum : ∑ i, logHeight₁ (x i) ≤ K * Hx := by
      calc ∑ i, logHeight₁ (x i) ≤ ∑ _i : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))), Hx :=
            Finset.sum_le_sum fun i _ => h_step_40667 i
        _ = K * Hx := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have h_step_13321 : G g₂ = G^[22] m := by
      have e1 : g₂ = G^[21] m := (Function.iterate_add_apply G 20 1 m).symm
      rw [e1, ← Function.iterate_succ_apply' G]
    have h_step_6614 : 2 * G g₂ ≤ G^[23] m := by
      have h : G g₂ + G g₂ ≤ G^[23] m := (h_step_14142 22 m _ _ h_step_13321.le h_step_13321.le).1
      omega
    have h_step_38958 : K ≤ G^[23] m := hcard.trans (hle 0 23 m (by norm_num))
    have h_step_33522 : K * (2 * G g₂) ≤ G^[24] m := (h_step_14142 23 m _ _ h_step_38958 h_step_6614).2.1
    have aux_sym_9727 : K * (2 * G g₂) ≤ G^[90] m := h_step_33522.trans (hle 24 90 m (by norm_num))
    have h_step_31705 : K * (2 * G g₂) * (finrank ℚ F + G (g' + finrank ℚ F) + G^[20] (m₁ + finrank ℚ F)) ≤
        G^[90] (m + finrank ℚ F) := by
      set aux_sym_1749 := m + finrank ℚ F with h_step_51704
      have hmb : m ≤ aux_sym_1749 := by rw [h_step_51704]; exact Nat.le_add_right _ _
      have h_step_21271 : finrank ℚ F ≤ aux_sym_1749 := by rw [h_step_51704]; exact Nat.le_add_left _ _
      have aux_sym_918 : K * (2 * G g₂) ≤ G^[24] aux_sym_1749 := h_step_33522.trans (hmono 24 24 m aux_sym_1749 le_rfl hmb)
      have h_step_47411 : g' ≤ G^[23] aux_sym_1749 := (by rw [h_step_36442]; exact h_step_6614 : g' ≤ G^[23] m).trans (hmono 23 23 m aux_sym_1749 le_rfl hmb)
      have hdb : ∀ i, finrank ℚ F ≤ G^[i] aux_sym_1749 := fun i => hmono 0 i _ _ (Nat.zero_le _) h_step_21271
      have s := (h_step_14142 23 aux_sym_1749 _ _ h_step_47411 (hdb 23)).1
      have h_step_18607 : G (g' + finrank ℚ F) ≤ G^[25] aux_sym_1749 := (h_step_14142 24 aux_sym_1749 _ _ s s).2.2.2.2.2
      have h_step_23652 : m₁ ≤ G^[1] aux_sym_1749 := hmono 1 1 m aux_sym_1749 le_rfl hmb
      have s' := (h_step_14142 1 aux_sym_1749 _ _ h_step_23652 (hdb 1)).1
      have h_step_39340 : G^[20] (m₁ + finrank ℚ F) ≤ G^[22] aux_sym_1749 :=
        (hmono 20 20 _ _ le_rfl s').trans (Function.iterate_add_apply G 20 2 aux_sym_1749).symm.le
      have t1 := (h_step_14142 25 aux_sym_1749 _ _ (hdb 25) h_step_18607).1
      have t2 := (h_step_14142 26 aux_sym_1749 _ _ t1 (h_step_39340.trans (hle 22 26 aux_sym_1749 (by norm_num)))).1
      have aux_sym_9222 := (h_step_14142 27 aux_sym_1749 _ _ (aux_sym_918.trans (hle 24 27 aux_sym_1749 (by norm_num))) t2).2.1
      exact aux_sym_9222.trans (hle 28 90 aux_sym_1749 (by norm_num))
    have r1 : (K : ℝ) * (2 * A) ≤ G^[90] m := by rw [h_step_53407]; exact_mod_cast aux_sym_9727
    have r2 : (K : ℝ) * (2 * A) * (d + c2 + c1) ≤ G^[90] (m + finrank ℚ F) := by
      rw [h_step_53407, h_step_23910, h_step_28825, h_step_14440]; exact_mod_cast h_step_31705
    have hK0 : (0 : ℝ) ≤ K * (2 * A) := by positivity
    calc ∑ i, logHeight₁ (x i) ≤ K * Hx := hsum
      _ ≤ K * (2 * A * (d + c2 * D + ST + c1)) := mul_le_mul_of_nonneg_left h_step_39941 (Nat.cast_nonneg _)
      _ = (K * (2 * A)) * ST + (K * (2 * A)) * (d + c2 * D + c1) := by ring
      _ ≤ G^[90] m * ST + G^[90] (m + finrank ℚ F) * D := by
        have e1 : (K * (2 * A)) * ST ≤ G^[90] m * ST := mul_le_mul_of_nonneg_right r1 h_step_6527
        have e2 : d + c2 * D + c1 ≤ (d + c2 + c1) * D := by
          have hnn : 0 ≤ (d + c1) * (D - 1) := mul_nonneg (add_nonneg aux_sym_6653 h_step_25428) (sub_nonneg.2 hD1)
          have aux_sym_8526 : d + c2 * D + c1 = (d + c2 + c1) * D - (d + c1) * (D - 1) := by ring
          rw [aux_sym_8526]; linarith
        have aux_sym_7858 : (K * (2 * A)) * (d + c2 * D + c1) ≤ (K * (2 * A)) * ((d + c2 + c1) * D) :=
          mul_le_mul_of_nonneg_left e2 hK0
        have aux_sym_755 : (K * (2 * A)) * ((d + c2 + c1) * D) ≤ G^[90] (m + finrank ℚ F) * D := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right r2 (by linarith)
        linarith

end AuxNs3019.AuxNs3294.AuxNs6077
