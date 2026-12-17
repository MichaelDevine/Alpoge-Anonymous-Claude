import Proofs.IntermediateField.IntermediateFieldAlgHomSubfieldMem
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly37
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal33
import Proofs.General.AuxLemmas1075
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs1809.Y
open MvPolynomial IntermediateField Set GT
open aux_sym_10583 (aux_sym_407)
open Fintype (card)
section fields
variable {k F K L σ τ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K]
theorem aux_sym_208 {z : σ → K} {P : MvPolynomial σ k} : P ∈ aux_sym_407 k z ↔ aeval z P = 0 := Iff.rfl
theorem aux_lem_29514 {z : σ → K} {x : σ → F} (h : aux_sym_407 k z ≤ aux_sym_407 k x) (f : τ → σ) : aux_sym_407 k (z ∘ f) ≤ aux_sym_407 k (x ∘ f) := fun P m => by
  rw [aux_sym_208, ← aeval_rename] at m ⊢
  exact h m
theorem aux_sym_2745 [IsAlgClosed k] {a : K} (h : IsAlgebraic k a) : ∃ c, algebraMap k K c = a :=
  minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))
theorem ext [IsAlgClosed F] [Finite τ] {η' : σ → K} {η : σ → F} (h : aux_sym_407 k η' = aux_sym_407 k η) (x' : τ → K) {A : MvPolynomial (σ ⊕ τ) k} (hA : A ∉ aux_sym_407 k (Sum.elim η' x')) :
    ∃ x : τ → F, aux_sym_407 k (Sum.elim η' x') ≤ aux_sym_407 k (Sum.elim η x) ∧ A ∉ aux_sym_407 k (Sum.elim η x) := by
  obtain ⟨K₀, _, _, h_step_565, j, j', rfl, rfl⟩ := aux_sym_10583.AuxNs2392.aux_decl_428 h
  obtain ⟨t, ht⟩ : ∃ t : MvPolynomial (σ ⊕ τ) k → MvPolynomial τ K₀, ∀ (M : Type) [Field M] [Algebra k M] (i : K₀ →ₐ[k] M) (y : τ → M) B,
      eval₂ i.toRingHom y (t B) = aeval (Sum.elim (i ∘ h_step_565) y) B := ⟨aeval (Sum.elim (C ∘ h_step_565) X), fun M _ _ i y B => by
    induction B using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, eval₂_add, hp, hq, map_add]
    | mul_X p l hp =>
      rw [map_mul, eval₂_mul, hp, map_mul, aeval_X, aeval_X]
      cases l <;> simp⟩
  let _ := j.toRingHom.toAlgebra
  let _ := j'.toRingHom.toAlgebra
  have : (aux_sym_407 K₀ x').IsPrime := RingHom.ker_isPrime _
  have a : t A ∉ vanishingIdeal K₀ (zeroLocus F (aux_sym_407 K₀ x')) := by
    rw [IsPrime.vanishingIdeal_zeroLocus]
    exact fun m => hA ((ht K j x' A).symm.trans m)
  obtain ⟨x, hx⟩ := not_forall.1 a
  obtain ⟨m, n⟩ := not_imp.1 hx
  exact ⟨x, fun B b => (ht F j' x B).symm.trans (m _ ((ht K j x' B).trans b)), fun b => n ((ht F j' x A).trans b)⟩
theorem aux_lem_22144 (aux_sym_7269 : AuxNs5378.auxDef_10264) [IsAlgClosed F] [Finite σ] [Finite τ] {η : σ → F} {ξ : τ → F} {I : Ideal (MvPolynomial (σ ⊕ τ) k)} (a : I ≤ aux_sym_407 k (Sum.elim η ξ))
    (b : ∀ A ∈ aux_sym_407 k η, rename Sum.inl A ∈ I) (c : ∀ x, I ≤ aux_sym_407 k (Sum.elim η x) → aux_sym_407 k (Sum.elim η ξ) ≤ aux_sym_407 k (Sum.elim η x)) : aux_sym_407 k (Sum.elim η ξ) ∈ I.minimalPrimes := by
  refine ⟨⟨RingHom.ker_isPrime _, a⟩, fun q ⟨p, l⟩ l' A m => by_contra fun n => ?_⟩
  obtain ⟨E, _, _, _, _, _, -, h⟩ := aux_sym_7269 k F
  obtain ⟨z, rfl⟩ := (h (σ ⊕ τ)).1 q p
  rw [← Sum.elim_comp_inl_inr z] at n l l'
  obtain ⟨x, u, v⟩ := ext (η := η) (le_antisymm (aux_lem_29514 l' Sum.inl) fun B m => by
    have := l (b B m)
    rwa [aux_sym_208, aeval_rename] at this) _ n
  exact v (c x (l.trans u) m)
theorem aux_sym_370 (ζ : σ → F) {W : IntermediateField k F} (le : W ≤ adjoin k (range ζ)) (aux_sym_5737 : W ≠ ⊥) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (z : σ → K) (i : W →ₐ[k] K) (u : W),
    aux_sym_407 k z = aux_sym_407 k ζ ∧ adjoin k (range z) = ⊤ ∧ ¬ ∃ c, algebraMap k K c = i u := by
  obtain ⟨u, m, n⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 aux_sym_5737)
  let z : σ → adjoin k (range ζ) := fun i => ⟨ζ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  refine ⟨adjoin k (range ζ), inferInstance, inferInstance, z, inclusion le, ⟨u, m⟩, Ideal.ext fun P => ?_,
    aux_sym_9017.AuxNs5970.aux_lem_29753 _ _ (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨z i, ⟨i, rfl⟩, rfl⟩)), fun ⟨c, e⟩ => n (mem_bot.2 ⟨c, congrArg Subtype.val e⟩)⟩
  rw [aux_sym_208, aux_sym_208, show aeval ζ P = (adjoin k (range ζ)).val (aeval z P) from (comp_aeval_apply z (adjoin k (range ζ)).val P).symm, map_eq_zero (adjoin k (range ζ)).val]
variable [Algebra F L] [Algebra k L] [IsScalarTower k F L]
theorem aux_sym_10091 (j : K →ₐ[k] L) (li : ∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ)) {z : σ → K} {x : σ → F} (h : aux_sym_407 k z ≤ aux_sym_407 k x)
    {P : MvPolynomial σ F} (hP : aeval (j ∘ z) P = 0) : eval x P = 0 := by
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (((LinearMap.ker (aeval z : _ →ₐ[k] K).toLinearMap).liftQ (aeval x : _ →ₐ[k] F).toLinearMap fun Q m => h m).comp
    (aeval z : _ →ₐ[k] K).toLinearMap.quotKerEquivRange.symm.toLinearMap)
  have e : ∀ Q : MvPolynomial σ k, l (aeval z Q) = aeval x Q := fun Q => by
    have := LinearMap.congr_fun hl ⟨aeval z Q, Q, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    exact this.trans (congrArg _ (LinearMap.quotKerEquivRange_symm_apply_image (aeval z : _ →ₐ[k] K).toLinearMap Q ⟨Q, rfl⟩))
  let ψ := Module.Basis.ofVectorSpace k K
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 (li _ ψ ψ.linearIndependent))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : L →ₗ[F] F, ∀ v, Λ (j v) = l v := ⟨(Finsupp.linearCombination F (l ∘ ψ)).comp r, LinearMap.congr_fun (ψ.ext (f₁ :=
    (((Finsupp.linearCombination F (l ∘ ψ)).comp r).restrictScalars k).comp j.toLinearMap) (f₂ := l) fun b => by
      have := LinearMap.congr_fun hr (Finsupp.single b 1)
      simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, Function.comp_apply, LinearMap.id_apply] at this
      simp [this])⟩
  have : ∀ P : MvPolynomial σ F, Λ (aeval (j ∘ z) P) = eval x P := fun P => by
    induction P using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | monomial m c =>
      have a : aeval (j ∘ z) (monomial m c) = c • j (aeval z (monomial m (1 : k))) := by simp [aeval_monomial, Algebra.smul_def, map_finsuppProd]
      rw [a, map_smul, hΛ, e]
      simp [aeval_monomial, eval_monomial]
  rw [← this, hP, map_zero]
theorem aux_lem_7174 (j : K →ₐ[k] L) (z : σ → K) (P : MvPolynomial σ k) : aeval (j ∘ z) (MvPolynomial.map (algebraMap k F) P) = j (aeval z P) :=
  (aeval_map_algebraMap F _ P).trans (comp_aeval_apply z j P).symm
variable [IsAlgClosed k] [CharZero k]
theorem aux_decl_16 (down : aux_sym_9017.AuxNs5791) [Finite σ] (j : K →ₐ[k] L) (aux_sym_5436 : ∀ (ι : Type) (y : ι → K), AlgebraicIndependent k y → AlgebraicIndependent F (j ∘ y)) (w : σ → K)
    (g : auxDef_13048 F (adjoin F (range (j ∘ w)))) {u : K} (u0 : ¬ ∃ c, algebraMap k K c = u) (hu : j u ∈ adjoin F (range (j ∘ w))) :
    auxDef_13048 k (adjoin k (range w)) ∧ adjoin k (range w) ≠ ⊥ := by
  rw [range_comp, ← aux_sym_9017.AuxNs4804.eq_of_alg_hom_lem_294] at g hu
  refine ⟨?_, fun z => u0 (aux_sym_2745 (by_contra fun n => ?_))⟩
  · have f := essFiniteType_iff.2 (fg_adjoin_of_finite (F := k) (finite_range w))
    generalize adjoin k (range w) = W at g f
    let j' : W →ₐ[k] adjoin F (j '' W) := ⟨(j.comp W.val : W →+* L).codRestrict _ fun a => subset_adjoin F _ ⟨a, a.2, rfl⟩, fun c => Subtype.ext ((j.comp W.val).commutes c)⟩
    have t : adjoin F (range j') = ⊤ := aux_sym_9017.AuxNs5970.aux_lem_29753 _ _ (adjoin.mono _ _ _ fun _ ⟨a, m, e⟩ => ⟨j' ⟨a, m⟩, ⟨_, rfl⟩, e⟩)
    obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' k W
    have i0 : AlgebraicIndependent k (W.val ∘ y) := hy.1.map' (f := W.val) Subtype.val_injective
    have i : AlgebraicIndependent F (j' ∘ y) := AlgebraicIndependent.of_comp (adjoin F (j '' W)).val (aux_sym_5436 ι (W.val ∘ y) i0)
    exact down k F _ W j' (fg_top_iff.2 f) ⟨t, (i.isTranscendenceBasis_iff_isAlgebraic.2 (aux_sym_9017.AuxNs6253.aux_sym_299 j' hy t)).cardinalMk_eq_trdeg.symm.trans hy.cardinalMk_eq_trdeg⟩ g
  · have a := algebraicIndependent_unique_type_iff.1 (aux_sym_5436 Unit (fun _ => u) (algebraicIndependent_unique_type_iff.2 n))
    rw [z, ← adjoin_empty, aux_sym_9017.AuxNs4804.eq_of_alg_hom_lem_294, image_empty, adjoin_empty] at hu
    obtain ⟨c, e⟩ := mem_bot.1 hu
    exact a (e ▸ isAlgebraic_algebraMap c : IsAlgebraic F (j u))
omit [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Field L] in
variable (F) in
theorem up (aux_sym_4751 : aux_sym_9017.auxDef_5391) [IsAlgClosed F] (f : aux_sym_9017.AuxNs15 k K) : ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra k L) (_ : IsScalarTower k F L) (j : K →ₐ[k] L),
    (∀ (ι : Type) (y : ι → K), AlgebraicIndependent k y → AlgebraicIndependent F (j ∘ y)) ∧
    ∀ (ι : Type) [Finite ι] (z : ι → K) (P : MvPolynomial ι F), aeval (j ∘ z) P = 0 ↔ ∀ x : ι → F, aux_sym_407 k z ≤ aux_sym_407 k x → eval x P = 0 := by
  obtain ⟨L, _, _, _, _, j, fr⟩ := aux_sym_4751.2 k K f F
  have li := (aux_sym_4751.1 k F L K j f (fun a h => mem_bot.2 (aux_sym_2745 h)) fr).2.1
  refine ⟨L, _, _, _, ‹_›, j, fun ι y h => algebraicIndependent_iff.2 fun P e => MvPolynomial.funext fun x => ?_, fun ι _ z P => ⟨fun e x h => aux_sym_10091 j li h e, fun h => ?_⟩⟩
  · rw [map_zero]
    exact aux_sym_10091 j li (fun Q m => by rw [algebraicIndependent_iff.1 h Q m]; exact zero_mem _) e
  have p : (aux_sym_407 F (j ∘ z)).IsPrime := RingHom.ker_isPrime _
  have l : (aux_sym_407 k z).map (MvPolynomial.map (algebraMap k F)) ≤ aux_sym_407 F (j ∘ z) := Ideal.map_le_iff_le_comap.2 fun Q m => (aux_lem_7174 j z Q).trans (by rw [aux_sym_208.1 m, map_zero])
  refine p.radical_le_iff.2 l ((vanishingIdeal_zeroLocus_eq_radical (K := F) _).le fun x m => h x fun Q n => ?_)
  exact (aeval_map_algebraMap F x Q).symm.trans (m _ (Ideal.mem_map_of_mem _ n))
end fields
open AuxNs (aux_sym_7787)
open AuxNs5378
open AuxNs6474 (AuxStruct196)
variable {K σ μ : Type} [Field K] [Algebra aux_sym_7787 K] {g : ℕ}
theorem aux_sym_196 (aux_sym_5331 : auxDef_4762) (o : 1 ≤ g) {P : MvPolynomial (Option Empty) aux_sym_7787} (p : AuxNs30 g P) {κ : Empty → K} {a a' : K} (h : aeval (·.elim a κ) P = 0) (h' : aeval (·.elim a' κ) P ≠ 0) :
    ∃ c, AuxStruct196 (U 1 g) c ∧ algebraMap aux_sym_7787 K c = a := by
  have e : ∀ b : K, (fun o : Option Empty => o.elim b κ) = fun _ => b := fun b => funext fun o => by
    cases o with
    | none => rfl
    | some x => exact x.elim
  rw [e] at h h'
  have v : ∀ b : K, Polynomial.aeval b (aeval (fun _ => Polynomial.X) P : Polynomial aux_sym_7787) = aeval (fun _ => b) P := fun b => by
    rw [comp_aeval_apply]
    simp only [Polynomial.aeval_X]
  obtain ⟨c, rfl⟩ := aux_sym_2745 (k := aux_sym_7787) (a := a) ⟨_, fun z => h' (by rw [← v, z, map_zero]), (v a).trans h⟩
  have i : (fun _ : Option Empty => ()).Injective := fun _ _ _ => Subsingleton.elim _ _
  refine ⟨c, (aux_sym_5331 aux_sym_7787 Unit Empty g (by simpa using o)).2.2.2.2.2.1 _ ⟨rename (fun _ => ()) P, fun z => h' ?_, p.aux_sym_9758 o i, (algebraMap aux_sym_7787 K).injective ?_⟩, rfl⟩
  · rw [rename_injective _ i (z.trans (map_zero _).symm), map_zero]
  · rw [aeval_rename, map_zero, ← h]
    exact comp_aeval_apply _ (Algebra.ofId aux_sym_7787 K) P
theorem lift {a : MvPolynomial σ K} (d : a.totalDegree ≤ g) (h : ∀ α, ∃ c, AuxStruct196 g c ∧ algebraMap aux_sym_7787 K c = a.coeff α) : ∃ b, AuxNs30 g b ∧ MvPolynomial.map (algebraMap aux_sym_7787 K) b = a := by
  classical
  choose c n e using h
  have i := (algebraMap aux_sym_7787 K).injective
  have : MvPolynomial.map (algebraMap aux_sym_7787 K) (∑ α ∈ a.support, monomial α (c α)) = a := by
    simp only [map_sum, map_monomial, e]
    exact a.as_sum.symm
  refine ⟨_, ⟨?_, fun α => ?_⟩, this⟩
  · rw [totalDegree, ← support_map_of_injective _ i, this]
    exact d
  · rw [i ((coeff_map _ _ α).symm.trans ((congrArg (·.coeff α) this).trans (e α).symm))]
    exact n α
theorem fin (aux_sym_3597 : aux_sym_1728) (h_step_40174 : mvpolyIdealOptionDef) [Fintype σ] [Fintype μ] (cd : card σ + card (σ ⊕ μ) ≤ g) (o : 2 ≤ g) {I : Ideal (MvPolynomial σ aux_sym_7787)} (hI : AuxNs620 g I) {z : σ → K}
    (mp : aux_sym_407 aux_sym_7787 z ∈ I.minimalPrimes) {a : Option μ → MvPolynomial σ aux_sym_7787} (ha : ∀ l, AuxNs30 g (a l)) (a0 : aeval z (a none) ≠ 0) {w : μ → K}
    (hw : ∀ i, aeval z (a none) * w i = aeval z (a (some i))) {Q : MvPolynomial μ aux_sym_7787} (q0 : Q ∉ aux_sym_407 aux_sym_7787 w) (hQ : AuxNs30 g Q) (F : IntermediateField ℚ aux_sym_7787)
    (hF : ∀ l α, (a l).coeff α ∈ F) (h : ∀ y : μ → aux_sym_7787, (∀ i, y i ∈ F) → aux_sym_407 aux_sym_7787 w ≤ aux_sym_407 aux_sym_7787 y → eval y Q = 0) :
    ∃ P ∉ aux_sym_407 aux_sym_7787 z, AuxNs30 (U 71 g) P ∧ ∀ y : σ → aux_sym_7787, (∀ i, y i ∈ F) → I ≤ aux_sym_407 aux_sym_7787 y → eval y P = 0 := by
  have c0 := Fintype.card_sum (α := σ) (β := μ)
  have l1 := aux_le_lem_2112 25 g
  have aux_sym_1247 := aux_le_lem_2112 60 g
  have aux_sym_2187 := aux_le_lem_2112 69 g
  have aux_sym_3 := (h_step_40174 K σ μ g (by omega)).2.1 I hI
  have aux_sym_10448 : AuxNs1704 (U 60 g) (Sum.elim z w) := ((h_step_40174 K σ (σ ⊕ μ) (U 25 g) (by omega)).1 z _ ⟨by omega, aux_sym_3 _ mp⟩ fun l => by
    cases l with
    | inl i => exact aux_lem_23044 z (by omega) i
    | inr i => exact ⟨_, _, (ha _).mono l1, (ha _).mono l1, a0, hw i⟩).mono (aux_sym_604 le_rfl)
  obtain ⟨P, p0, hP, aux_sym_3308⟩ := ((h_step_40174 K σ μ (U 69 g) (by omega)).2.2.1 _ mp.1.1).1
  refine ⟨P, p0, hP.mono (aux_sym_604 le_rfl), fun y m l => by_contra fun n => ?_⟩
  have gp : ∀ A, AuxNs30 (U 69 g) A → aeval y A = 0 → A ∈ aux_sym_407 aux_sym_7787 z := fun A s e => by_contra fun c => by
    obtain ⟨B, rfl⟩ := aux_sym_3308 A c s
    exact n ((map_mul (aeval y) A B).trans (by rw [e, zero_mul]))
  have : (aux_sym_407 aux_sym_7787 y).IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, aux_sym_3042, lq⟩ := Ideal.exists_minimalPrimes_le l
  have s : aux_sym_10453 (U 69 g) z y := (aux_sym_11009.self z).aux_sym_10448 ⟨(mp.2 aux_sym_3042.1 ((aux_sym_3 q aux_sym_3042).le fun A u v => gp A (v.mono aux_sym_2393) (lq u))).trans lq, gp⟩
  obtain ⟨w', s'⟩ := (aux_sym_3597 aux_sym_7787 σ μ (U 60 g) (by omega) inferInstance).1 K z y w (s.aux_sym_19 (aux_sym_604 le_rfl))
  have le : aux_sym_407 aux_sym_7787 (Sum.elim z w) ≤ aux_sym_407 aux_sym_7787 (Sum.elim y w') := aux_sym_10448.2.le fun A u v => (s' A v).1 u
  have aux_sym_3129 : aeval y (a none) ≠ 0 := fun e => a0 ((s _ ((ha _).mono aux_sym_2187)).2 e)
  have aux_sym_7006 : ∀ l, aeval y (a l) ∈ F := fun l => eval₂_mem (fun α _ => hF l α) m
  have aux_sym_5996 : ∀ i, w' i ∈ F := fun i => by
    have := @le (rename Sum.inl (a none) * X (Sum.inr i) - rename Sum.inl (a (some i))) (by
      rw [aux_sym_208, map_sub, map_mul, aeval_rename, aeval_rename, aeval_X]
      exact sub_eq_zero.2 (hw i))
    rw [aux_sym_208, map_sub, map_mul, aeval_rename, aeval_rename, aeval_X, sub_eq_zero, mul_comm] at this
    exact (eq_div_of_mul_eq aux_sym_3129 this : w' i = _) ▸ div_mem (aux_sym_7006 _) (aux_sym_7006 _)
  have := (s' _ ((hQ.mono aux_sym_1247).aux_sym_9758 (by omega) Sum.inr_injective)).2 (by rw [aeval_rename]; exact h w' aux_sym_5996 (aux_lem_29514 le Sum.inr))
  rw [aeval_rename] at this
  exact q0 this
open AuxNs2186.W in
theorem aux_sym_4440 (u : ∀ i g, U i g ≤ aux_sym_2532 7 ((20 + 1) * i) g) {C₁ C₂ C₃ : ℕ → ℕ} (b₁ : ∀ s, C₁ s ≤ aux_sym_2532 8 (100 ^ 1) s) (b₂ : ∀ s, C₂ s ≤ aux_sym_2532 7 (100 ^ 4) s) (b₃ : ∀ s, C₃ s ≤ aux_sym_2532 19 (100 ^ 2) s) :
    ∃ g₀ g₂ g₄ : ℕ → ℕ, ∀ s, 3 * (s + C₁ s * s) + C₁ s + 4 ≤ g₀ s ∧ U 1 (C₂ (U 25 (g₀ s)) + U 25 (g₀ s)) ≤ g₂ s ∧ C₃ (U 35 (g₂ s)) + U 35 (g₂ s) ≤ g₄ s ∧
      U 71 (g₄ s) ≤ aux_sym_2532 19 (100 ^ 3) s := by
  refine ⟨_, _, _, fun s => ⟨le_rfl, le_rfl, le_rfl, ?_⟩⟩
  have a : aux_sym_5701 19 100 s (C₁ s) := (aux_sym_5701.aux_sym_387 (j := 0) (b₁ s) .aux_decl_256).mono
  have a0 : aux_sym_5701 19 105 s (3 * (s + C₁ s * s) + C₁ s + 4) := .aux_decl_289 (.add (.mul .aux_sym_373 (.add .aux_decl_256 (.mul a .aux_decl_256))) a.mono)
  generalize 3 * (s + C₁ s * s) + C₁ s + 4 = g₀ at a0
  have a1 : aux_sym_5701 19 1000 s (U 25 g₀) := (aux_sym_5701.aux_sym_387 (u 25 g₀) a0).mono
  generalize U 25 g₀ = g₁ at a1
  have n : aux_sym_5701 19 2 s (100 ^ 4) := .pow .aux_sym_373 .aux_sym_373
  have a2 : aux_sym_5701 19 1002 s (C₂ g₁) := aux_sym_5701.aux_decl_214 (k := 18) ((b₂ g₁).trans (aux_le_lem_2605 (by omega) le_rfl le_rfl)) a1 n.mono
  have a3 : aux_sym_5701 19 2000 s (U 35 (U 1 (C₂ g₁ + g₁))) := (aux_sym_5701.aux_sym_387 (u 35 _) (aux_sym_5701.aux_sym_387 (u 1 _) (a2.add a1.mono))).mono
  generalize U 35 (U 1 (C₂ g₁ + g₁)) = g₃ at a3
  have aux_sym_6438 : aux_sym_5701 19 12000 s (C₃ g₃) := (aux_sym_5701.aux_sym_387 (b₃ g₃) a3).mono
  exact (aux_sym_5701.aux_sym_387 (u 71 _) (aux_sym_6438.add a3.mono)).mono
end AuxNs2186.AuxNs1809.Y
