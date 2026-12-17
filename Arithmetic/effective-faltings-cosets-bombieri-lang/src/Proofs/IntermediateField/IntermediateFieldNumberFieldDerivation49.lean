module
public import Proofs.MvPolynomial.MvpolyMatrixDet138
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly86
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32
public import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleLe2
public import Proofs.MvPolynomial.MvpolyAlgHomLogEq

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3816.AuxNs100
open NumberField Height Module MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs6077

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {Y : Type} [Fintype Y] {n : ℕ}

abbrev AuxNs73 (γ : Type) (r : ℕ) (Y : Type) (n : ℕ) : Type := (γ ⊕ Fin (r + 1)) ⊕ (Y × Fin n)

def aux_sym_77 (c : γ → k) (ξ : Fin (r + 1) → K) (y : Y → Fin n → K) : AuxNs73 γ r Y n → K :=
  Sum.elim (Sum.elim (fun j => algebraMap k K (c j)) ξ) fun p => y p.1 p.2

def aux_decl_202 (U : Finset γ) (T : Finset (Fin (r + 1))) (Y : Type) (n : ℕ) : Finset (AuxNs73 γ r Y n) :=
  (U.disjSum T).map ⟨Sum.inl, Sum.inl_injective⟩

def auxDef_11058 (U : Finset γ) (T : Finset (Fin (r + 1))) (Y : Type) (n : ℕ) : U ⊕ T ≃ aux_decl_202 U T Y n :=
  Equiv.ofBijective (fun a => ⟨.inl (Sum.map Subtype.val Subtype.val a), by cases a <;> simp [aux_decl_202]⟩) (by
    constructor
    · intro a b h
      have h' := congrArg Subtype.val h
      cases a <;> cases b <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h' <;>
        first | exact absurd h' id | (congr 1; exact Subtype.ext h')
    · rintro ⟨x, hx⟩
      simp only [aux_decl_202, Finset.mem_map, Finset.mem_disjSum, Function.Embedding.coeFn_mk] at hx
      obtain ⟨x, (⟨j, hj, rfl⟩ | ⟨t, ht, rfl⟩), rfl⟩ := hx
      · exact ⟨.inl ⟨j, hj⟩, rfl⟩
      · exact ⟨.inr ⟨t, ht⟩, rfl⟩)

variable {c : γ → k} {ξ : Fin (r + 1) → K} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem aux_eq_lem_16654 (y : Y → Fin n → K) (a : U ⊕ T) :
    aux_sym_77 c ξ y (auxDef_11058 U T Y n a) = finsetDef_443 c U ξ T a := by
  cases a <;> rfl

theorem aux_eq_lem_6003 (y : Y → Fin n → K) :
    (fun t : aux_decl_202 U T Y n => aux_sym_77 c ξ y t) = finsetDef_443 c U ξ T ∘ (auxDef_11058 U T Y n).symm := by
  funext t
  obtain ⟨a, rfl⟩ := (auxDef_11058 U T Y n).surjective t
  simp [aux_eq_lem_16654]

private theorem aux_sym_10023 {g : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using h.2

theorem aux_lem_15362 {g : ℕ} {τ τ' R : Type} [CommRing R] {v : τ → R} (e : τ' ≃ τ) {x : R}
    (h : aux_sym_9536 g v x) : aux_sym_9536 g (v ∘ e) x := by
  obtain ⟨H, h0, hb, he⟩ := h
  have hf : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h => h0 (rename_injective _ hf (by simpa using h)),
    aux_sym_10023 hf hb, ?_⟩
  have hc : (fun o : Option τ' => o.elim x (v ∘ e)) ∘ Option.map e.symm = fun o => o.elim x v := by
    funext o
    cases o <;> simp
  rw [aeval_rename, hc, he]

theorem intermediate_field_lem_50 {τ : Type} {v : τ → K} (aux_sym_6589 : AlgebraicIndependent ℚ v) {e : ℕ} {x : K}
    (hx : aux_sym_9536 e v x) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x := by
  obtain ⟨aux_sym_5331, hp0, hpx⟩ := AuxNs32.AuxNs2626.aux_sym_6781 aux_sym_6589 hx
  let f : Algebra.adjoin ℚ (Set.range v) →+* IntermediateField.adjoin ℚ (Set.range v) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range v))).toRingHom
  have hf : Function.Injective f := Subalgebra.inclusion_injective _
  refine ⟨aux_sym_5331.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  convert hpx using 2
  exact RingHom.ext fun _ => rfl

private theorem sum_eq_lem_245 {β : Type} (d : β → Derivation ℚ K K) (s : Finset β) (a : β → K) (x : K) :
    (∑ b ∈ s, a b • d b) x = ∑ b ∈ s, a b * d b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem aux_lem_319 {F : Type} [Field F] (z : AuxStruct13 K F) : z.val 1 = 1 := by
  rw [AuxStruct13.val, dif_pos z.A.one_mem]
  exact map_one z.φ

variable {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ} {o : Fin (r + 1)}

theorem aux_lem_5438 {G : ℕ → ℕ} (hL : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) {Φ : ω.AuxNs1344 o ξ}
    (hT : Φ.n = T.card) (hind : AlgebraicIndependent ℚ (finsetDef_443 c U ξ T)) (y : Y → Fin Φ.n → K)
    (hy0 : ∀ f m, y f m ≠ 0) {m : ℕ}
    (hm : Fintype.card (AuxNs73 γ r Y Φ.n) + 2 ≤ m)
    (aux_sym_2965 : ∀ i, aux_sym_9536 m (finsetDef_443 c U ξ T) (aux_sym_77 c ξ y i)) :
    ∃ (P : aux_sym_4157.Pair) (aux_sym_9859 : Fin P.n → Fin (P.M + 1)) (emb : P.K →+* K) (e : Fin P.n ≃ U ⊕ T)
      (u : Y → Fin P.n → P.K) (σ : T ≃ Fin Φ.n),
      Function.Injective emb ∧ auxDef_4018 (G m) P aux_sym_9859 ∧ aux_sym_8946.auxDef_5423 P aux_sym_9859 ∧
      (∀ i, emb (P.x (aux_sym_9859 i)) = finsetDef_443 c U ξ T (e i)) ∧
      (∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 K F),
        logHeight (fun b => z.val (emb (P.x b))) ≤ ∑ i, logHeight₁ (z.val (aux_sym_77 c ξ y i))) ∧
      (∀ f s, AuxNs6360 1 P.x (u f s)) ∧
      (∀ f s, (∃ j : U, emb (u f s) = algebraMap k K (c j)) ∨ ∃ m, emb (u f s) = y f m) ∧
      ∀ f, matrixDetDef_17 Φ (y f) = (Matrix.of fun i' i => Φ.D i (ξ (σ.symm i'))).det *
        (∏ j : U, algebraMap k K (c j)) * emb (P.aux_sym_10671 (u f)) := by
  classical
  haveI := AuxNs5603.aux_lem_26268 (k := k) (K := K)
  have hrange : Set.range (fun t : aux_decl_202 U T Y Φ.n => aux_sym_77 c ξ y t) = Set.range (finsetDef_443 c U ξ T) := by
    rw [aux_eq_lem_6003, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  have h_step_40328 : AlgebraicIndependent ℚ fun t : aux_decl_202 U T Y Φ.n => aux_sym_77 c ξ y t := by
    rw [aux_eq_lem_6003]
    exact hind.comp _ (auxDef_11058 U T Y Φ.n).symm.injective
  have h_step_39219 : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (finsetDef_443 c U ξ T))) (aux_sym_77 c ξ y i) :=
    fun i => intermediate_field_lem_50 hind (aux_sym_2965 i)
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : aux_decl_202 U T Y Φ.n => aux_sym_77 c ξ y t))
      (aux_sym_77 c ξ y i) := by
    rw [hrange]
    exact h_step_39219
  obtain ⟨aux_sym_1508, h_step_35907⟩ := aux_lem_11435 (aux_sym_77 c ξ y) (aux_decl_202 U T Y Φ.n) h_step_40328 halg
  have h_step_29329 : ∀ i, aux_sym_9536 m (fun t : aux_decl_202 U T Y Φ.n => aux_sym_77 c ξ y t) (aux_sym_77 c ξ y i) := fun i => by
    rw [aux_eq_lem_6003]
    exact aux_lem_15362 (auxDef_11058 U T Y Φ.n).symm (aux_sym_2965 i)
  have h_step_55255 := of_derivation_finset_lem_3 hL hG (aux_sym_77 c ξ y) (aux_decl_202 U T Y Φ.n) aux_sym_1508 m hm h_step_40328 h_step_29329
  have h_step_40667 : ∀ i, aux_sym_77 c ξ y i ≠ 0 →
      ((aux_sym_313 (aux_sym_77 c ξ y) ((Fintype.equivFin (AuxNs73 γ r Y Φ.n) i).succ) : _) : K) = aux_sym_77 c ξ y i := by
    intro i hi
    simp [aux_sym_313, cardDef_55, auxDef_271, hi]
  have h_step_31574 : ∀ s, aux_sym_77 c ξ y ((aux_decl_202 U T Y Φ.n).equivFin.symm s) =
      finsetDef_443 c U ξ T ((auxDef_11058 U T Y Φ.n).symm ((aux_decl_202 U T Y Φ.n).equivFin.symm s)) :=
    fun s => congrFun (aux_eq_lem_6003 y) _
  have h_step_1219 : ∀ s, aux_sym_77 c ξ y ((aux_decl_202 U T Y Φ.n).equivFin.symm s) ≠ 0 := fun s => by
    rw [h_step_31574]; exact hind.ne_zero _
  have aux_sym_9549 : ∀ s, ∃ D : Derivation ℚ K K, ∀ x : gen (aux_sym_77 c ξ y),
      D (algebraMap (gen (aux_sym_77 c ξ y)) K x) = algebraMap (gen (aux_sym_77 c ξ y)) K (aux_sym_1508 s x) :=
    fun s => IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (aux_sym_1508 s)
  choose AuxStruct54 h_step_21322 using aux_sym_9549
  have h_step_34395 : ∀ s' s, AuxStruct54 s (aux_sym_77 c ξ y ((aux_decl_202 U T Y Φ.n).equivFin.symm s')) = if s' = s then 1 else 0 := by
    intro s' s
    have h := congrArg (algebraMap (gen (aux_sym_77 c ξ y)) K) (h_step_35907 s' s)
    have hx : algebraMap (gen (aux_sym_77 c ξ y)) K ((aux_decl_605 (aux_sym_77 c ξ y) aux_sym_1508).x (auxDef_812 (aux_decl_202 U T Y Φ.n) s')) =
        aux_sym_77 c ξ y ((aux_decl_202 U T Y Φ.n).equivFin.symm s') := h_step_40667 _ (h_step_1219 s')
    have h2 := (h_step_21322 s ((aux_decl_605 (aux_sym_77 c ξ y) aux_sym_1508).x (auxDef_812 (aux_decl_202 U T Y Φ.n) s'))).trans h
    rw [hx] at h2
    rw [h2]
    by_cases hs : s' = s
    · rw [if_pos hs]
      exact (congrArg (algebraMap (gen (aux_sym_77 c ξ y)) K) (if_pos hs)).trans (map_one _)
    · rw [if_neg hs]
      exact (congrArg (algebraMap (gen (aux_sym_77 c ξ y)) K) (if_neg hs)).trans (map_zero _)
  set e : Fin (aux_decl_202 U T Y Φ.n).card ≃ U ⊕ T := (aux_decl_202 U T Y Φ.n).equivFin.symm.trans (auxDef_11058 U T Y Φ.n).symm
    with he
  have h_step_45102 : ∀ s, aux_sym_77 c ξ y ((aux_decl_202 U T Y Φ.n).equivFin.symm s) = finsetDef_443 c U ξ T (e s) := h_step_31574
  have h_step_48421 : ∀ a b, AuxStruct54 (e.symm b) (finsetDef_443 c U ξ T a) = if a = b then 1 else 0 := by
    intro a b
    have h := h_step_34395 (e.symm a) (e.symm b)
    rw [h_step_45102, Equiv.apply_symm_apply] at h
    rw [h]
    exact if_congr e.symm.injective.eq_iff rfl rfl
  have hchain : ∀ i (x : K), IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (finsetDef_443 c U ξ T))) x →
      Φ.D i x = ∑ t : T, Φ.D i (ξ t) * AuxStruct54 (e.symm (.inr t)) x := by
    intro i x hx
    let aux_sym_4596 : Derivation ℚ K K := (Φ.D i).restrictScalars ℚ - ∑ a : U ⊕ T, Φ.D i (finsetDef_443 c U ξ T a) • AuxStruct54 (e.symm a)
    have h_step_16601 : aux_sym_4596 x = 0 := by
      refine IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 (E := ℚ) (C := K) (K := K) aux_sym_4596 ?_ hx
      rintro _ ⟨a, rfl⟩
      simp only [aux_sym_4596, Derivation.sub_apply, sum_eq_lem_245, h_step_48421, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Derivation.coe_restrictScalars, sub_self]
    have h : Φ.D i x - ∑ a, Φ.D i (finsetDef_443 c U ξ T a) * AuxStruct54 (e.symm a) x = 0 := by
      rw [← sum_eq_lem_245]
      exact h_step_16601
    rw [sub_eq_zero.1 h, Fintype.sum_sum_type]
    simp [finsetDef_443]
  obtain ⟨σ₀⟩ : Nonempty (T ≃ Fin Φ.n) := ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])⟩
  obtain ⟨u, h_step_24134⟩ : ∃ u : Y → Fin (aux_decl_202 U T Y Φ.n).card → gen (aux_sym_77 c ξ y), u = fun f s =>
      aux_sym_313 (aux_sym_77 c ξ y) ((Fintype.equivFin (AuxNs73 γ r Y Φ.n)
        (Sum.elim (fun j : U => Sum.inl (Sum.inl j.1)) (fun t : T => Sum.inr (f, σ₀ t)) (e s))).succ) := ⟨_, rfl⟩
  have hc0 : ∀ j : U, algebraMap k K (c j) ≠ 0 := fun j => hind.ne_zero (.inl j)
  have hu : ∀ f s, algebraMap (gen (aux_sym_77 c ξ y)) K (u f s) =
      Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) (e s) := by
    intro f s
    obtain ⟨a, ha⟩ : ∃ a, e s = a := ⟨_, rfl⟩
    rw [h_step_24134]
    dsimp only
    rw [ha]
    cases a with
    | inl j =>
      simp only [Sum.elim_inl, IntermediateField.algebraMap_apply]
      exact h_step_40667 (Sum.inl (Sum.inl j.1)) (hc0 j)
    | inr t =>
      simp only [Sum.elim_inr, IntermediateField.algebraMap_apply]
      exact h_step_40667 (Sum.inr (f, σ₀ t)) (show y f (σ₀ t) ≠ 0 from hy0 f (σ₀ t))
  refine ⟨aux_decl_605 (aux_sym_77 c ξ y) aux_sym_1508, auxDef_812 (aux_decl_202 U T Y Φ.n), algebraMap (gen (aux_sym_77 c ξ y)) K, e, u, σ₀,
    (algebraMap (gen (aux_sym_77 c ξ y)) K).injective, h_step_55255, h_step_35907, fun i => (h_step_40667 _ (h_step_1219 i)).trans (h_step_45102 i),
    ?_, ?_, ?_, ?_⟩
  ·
    intro F _ _ z
    refine (aux_sym_5167.V.AuxNs1561.sum_le_lem_110 _).trans ?_
    rw [Fin.sum_univ_succ]
    have h0 : algebraMap (gen (aux_sym_77 c ξ y)) K ((aux_decl_605 (aux_sym_77 c ξ y) aux_sym_1508).x 0) = 1 := by
      show cardDef_55 (aux_sym_77 c ξ y) 0 = 1
      simp [cardDef_55]
    erw [h0]
    rw [aux_lem_319, logHeight₁_one, zero_add]
    refine le_of_eq_of_le (Equiv.sum_comp (Fintype.equivFin (AuxNs73 γ r Y Φ.n)) (fun b =>
      logHeight₁ (z.val (algebraMap (gen (aux_sym_77 c ξ y)) K ((aux_decl_605 (aux_sym_77 c ξ y) aux_sym_1508).x b.succ))))).symm
      (Finset.sum_le_sum fun i _ => ?_)
    by_cases hi : aux_sym_77 c ξ y i = 0
    · have h1 : algebraMap (gen (aux_sym_77 c ξ y)) K
          ((aux_decl_605 (aux_sym_77 c ξ y) aux_sym_1508).x ((Fintype.equivFin (AuxNs73 γ r Y Φ.n)) i).succ) = 1 := by
        show cardDef_55 (aux_sym_77 c ξ y) ((Fintype.equivFin (AuxNs73 γ r Y Φ.n)) i).succ = 1
        simp [cardDef_55, auxDef_271, hi]
      rw [h1, aux_lem_319, logHeight₁_one]
      exact zero_le_logHeight₁ _
    · exact le_of_eq (congrArg (fun x => logHeight₁ (z.val x)) (h_step_40667 i hi))
  ·
    intro f s
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin ((aux_decl_605 (aux_sym_77 c ξ y) aux_sym_1508).M + 1), u f s = (aux_decl_605 (aux_sym_77 c ξ y) aux_sym_1508).x b₀ :=
      ⟨(Fintype.equivFin (AuxNs73 γ r Y Φ.n)
        (Sum.elim (fun j : U => Sum.inl (Sum.inl j.1)) (fun t : T => Sum.inr (f, σ₀ t)) (e s))).succ,
        by rw [h_step_24134]; rfl⟩
    refine ⟨X b₀, 1, ⟨by simp, by rw [support_X]; simp⟩, ⟨by simp, by simp⟩, by simp, ?_⟩
    rw [hb₀, map_one, one_mul, aeval_X]
  ·
    intro f s
    have h := hu f s
    obtain ⟨a, ha⟩ : ∃ a, e s = a := ⟨_, rfl⟩
    rw [ha] at h
    cases a with
    | inl j => exact .inl ⟨j, h⟩
    | inr t => exact .inr ⟨σ₀ t, h⟩
  ·
    intro f
    have aux_sym_5417 : algebraMap (gen (aux_sym_77 c ξ y)) K ((aux_decl_605 (aux_sym_77 c ξ y) aux_sym_1508).aux_sym_10671 (u f)) =
        (Matrix.of fun a b : U ⊕ T => AuxStruct54 (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a).det := by
      show algebraMap (gen (aux_sym_77 c ξ y)) K (Matrix.of fun i j => aux_sym_1508 j (u f i) / u f i).det = _
      rw [RingHom.map_det]
      conv_lhs => rw [← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext a b
      have h1 := hu f (e.symm a)
      rw [Equiv.apply_symm_apply] at h1
      simp only [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
      rw [← h1]
      exact congrArg (· / _) (h_step_21322 (e.symm b) (u f (e.symm a))).symm
    have h_step_8435 : (Matrix.of fun a b : U ⊕ T => AuxStruct54 (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a).det =
        (∏ j : U, (algebraMap k K (c j))⁻¹) *
          (Matrix.of fun t t' : T => AuxStruct54 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det := by
      set N := Matrix.of fun a b : U ⊕ T => AuxStruct54 (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a with hN
      have h12 : N.toBlocks₁₂ = 0 := by
        ext j t
        have h := h_step_48421 (.inl j) (.inr t)
        simp only [finsetDef_443, Sum.elim_inl] at h
        simp [N, Matrix.toBlocks₁₂, h]
      have h_step_11541 : N.toBlocks₁₁ = Matrix.diagonal fun j : U => (algebraMap k K (c j))⁻¹ := by
        ext j j'
        have h := h_step_48421 (.inl j) (.inl j')
        simp only [finsetDef_443, Sum.elim_inl] at h
        by_cases hj : j = j'
        · subst hj
          simp [N, Matrix.toBlocks₁₁, h]
        · simp [N, Matrix.toBlocks₁₁, h, hj]
      have h_step_11716 : N.toBlocks₂₂ = Matrix.of fun t t' : T => AuxStruct54 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t) := by
        ext t t'
        simp [N, Matrix.toBlocks₂₂]
      rw [← Matrix.fromBlocks_toBlocks N, h12, Matrix.det_fromBlocks_zero₁₂, h_step_11541, h_step_11716, Matrix.det_diagonal]
    have h_step_55390 : matrixDetDef_17 Φ (y f) =
        (Matrix.of fun t t' : T => AuxStruct54 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det *
          (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det := by
      have hB : (Matrix.of fun m i' : Fin Φ.n => AuxStruct54 (e.symm (.inr (σ₀.symm i'))) (y f m) / y f m) =
          (Matrix.of fun t t' : T => AuxStruct54 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).submatrix σ₀.symm σ₀.symm := by
        ext m i'
        simp
      rw [← Matrix.det_submatrix_equiv_self σ₀.symm
        (Matrix.of fun t t' : T => AuxStruct54 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)), ← hB, ← Matrix.det_mul]
      unfold matrixDetDef_17
      congr 1
      ext m i
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [hchain i (y f m) (h_step_39219 (.inr (f, m))), Finset.sum_div, ← σ₀.symm.sum_comp]
      refine Finset.sum_congr rfl fun i' _ => ?_
      ring
    have aux_sym_8200 : (∏ j : U, algebraMap k K (c j)) * ∏ j : U, (algebraMap k K (c j))⁻¹ = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (hc0 j)
    have key : matrixDetDef_17 Φ (y f) = (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det *
        (∏ j : U, algebraMap k K (c j)) * ((∏ j : U, (algebraMap k K (c j))⁻¹) *
          (Matrix.of fun t t' : T => AuxStruct54 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det) := by
      rw [h_step_55390]
      calc _ = (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det *
            (((∏ j : U, algebraMap k K (c j)) * ∏ j : U, (algebraMap k K (c j))⁻¹) *
              (Matrix.of fun t t' : T => AuxStruct54 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det) := by
            rw [aux_sym_8200]; ring
        _ = _ := by ring
    rw [← h_step_8435, ← aux_sym_5417] at key
    exact key

end AuxNs3019.AuxNs3294.AuxNs3816.AuxNs100
