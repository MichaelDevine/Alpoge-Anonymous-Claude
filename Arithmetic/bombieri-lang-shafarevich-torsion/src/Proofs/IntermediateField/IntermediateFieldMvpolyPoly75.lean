import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.MvPolynomial.MvpolyPolySubmodule11
import Proofs.MvPolynomial.MvpolyCardCoeff2
import Proofs.MvPolynomial.MvpolyPolyFinrank7
set_option autoImplicit false

namespace AuxNs6005.M.P
end AuxNs6005.M.P
namespace AuxNs3345.M.P
open AuxNs6005 AuxNs6005.M.P
variable [AuxNs51]
open MvPolynomial IntermediateField aux_sym_10583 AuxNs5267 AuxNs3482 aux_sym_5167.V.aux_sym_7037 AuxNs3482.B.Z AuxNs3345.M.K
open AuxNs3482.C (aux_sym_7649)
noncomputable section
attribute [local irreducible] AuxNs3482.aux_sym_8248
variable {K L F R A τ τ' : Type} [Field K] [Field L] [Field F] [CommRing R] [CommRing A] {N d g : ℕ}

def aux_decl_220 (u : aux_sym_2678 (N + 1) d → R) : AuxStruct153 N R := ∑ μ : aux_sym_2678 (N + 1) d with ∑ i, (μ i : ℕ) = d, monomial (aux_sym_98 μ).tail (u μ)
theorem aux_eq_lem_12980 (u : aux_sym_2678 (N + 1) d → K) : aux_sym_1602 (aux_sym_7649 u) = aux_decl_220 u := sum_eq_lem_926 u
theorem mvpoly_eq_of_ring_hom_lem_27 (φ : R →+* A) (u : aux_sym_2678 (N + 1) d → R) : MvPolynomial.map φ (aux_decl_220 u) = aux_decl_220 (φ ∘ u) := by
  simp only [aux_decl_220, map_sum, map_monomial, Function.comp]
theorem coeff_eq_of_sum_lem_4 (u : aux_sym_2678 (N + 1) d → R) {μ : aux_sym_2678 (N + 1) d} (e : ∑ i, (μ i : ℕ) = d) : (aux_decl_220 u).coeff (aux_sym_98 μ).tail = u μ :=
  coeff_sum_eq_of_finset_lem_2 _ (fun μ : aux_sym_2678 (N + 1) d => (aux_sym_98 μ).tail) u finset_sum_eq_lem_71 (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)
theorem alg_hom_aeval_eq_lem_6 [Algebra R A] (u : aux_sym_2678 (N + 1) d → R) (w : Fin (N + 1) → A) : aeval w (aux_decl_220 u) = eval w (aux_decl_220 (algebraMap R A ∘ u)) := by
  rw [← mvpoly_eq_of_ring_hom_lem_27, eval_map, aeval_def]
def up (a : aux_sym_2678 (N + 1) d → τ) (b : Fin (N + 1) → τ) : MvPolynomial τ ℤ :=
  ∑ μ : aux_sym_2678 (N + 1) d with ∑ i, (μ i : ℕ) = d, X (a μ) * ∏ i, X (b i) ^ (μ i.succ : ℕ)
theorem aeval_eval_eq_lem_5 (v : τ → A) (a : aux_sym_2678 (N + 1) d → τ) (b : Fin (N + 1) → τ) : aeval v (up a b) = eval (v ∘ b) (aux_decl_220 (v ∘ a)) := by
  simp only [up, aux_decl_220, map_sum, eval_monomial, map_mul, map_prod, map_pow, aeval_X]
  exact Finset.sum_congr rfl fun μ _ => by rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl
theorem aux_lem_19769 (a : aux_sym_2678 (N + 1) d → τ) (b : Fin (N + 1) → τ) (h : N ≤ g) (h' : d ≤ g) : aux_sym_388 (T 5 g) (up a b) := by
  refine aux_lem_8377 ((aux_sym_3452 τ _ _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun μ _ => aux_sym_1517 (aux_sym_768 _) ((aux_sym_3452 τ _ d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun i _ =>
    aux_lem_8377 ((aux_sym_3452 τ τ 1 0 _ 0).2.2.2.2.2.2.2.1 (aux_sym_768 (b i)) _) ((mul_one _).trans_le (μ i.succ).is_le)).2).1 ?_
  have x : ∀ {j a}, a ≤ g → Le j (T 0 g) a := fun l => .aux_decl_256 (l.trans (aux_le_lem_4708 0 g))
  refine aux_decl_769 4 0 (.add (.add .aux_sym_373 (.mul (.aux_sym_224 (Finset.card_fin _).le (.add (x h) .aux_sym_373)) (x h'))) (.aux_sym_224 ((Finset.card_filter_le _ _).trans_eq ?_)
    (.pow (b := N + 2) (.add (x h') (b := 1) .aux_sym_373) (.add (x h) .aux_sym_373))))
  simp
theorem aux_sym_10745 {v : τ → L} {v' : τ → F} (h : AuxNs3351 v v') {x : τ' → L} {x' : τ' → F} (q : ∀ i, ∃ p q : MvPolynomial τ ℤ,
    aeval v' q ≠ 0 ∧ aeval v q * x i = aeval v p ∧ aeval v' q * x' i = aeval v' p) : AuxNs3351 x x' := fun f e => by
  obtain ⟨p, q, n, a, b⟩ : ∃ p q : MvPolynomial τ ℤ, aeval v' q ≠ 0 ∧ aeval v q * aeval x f = aeval v p ∧ aeval v' q * aeval x' f = aeval v' p := by
    clear e
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨C a, 1, by simp, by simp, by simp⟩
    | add f f' a b =>
      obtain ⟨p, q, n, a1, a2⟩ := a
      obtain ⟨p', q', n', aux_sym_8407, aux_sym_6691⟩ := b
      exact ⟨p * q' + p' * q, q * q', by simp [n, n'], by simp only [map_add, map_mul, ← a1, ← aux_sym_8407]; ring,
        by simp only [map_add, map_mul, ← a2, ← aux_sym_6691]; ring⟩
    | mul_X f i a =>
      obtain ⟨p', q', n', aux_sym_8407, aux_sym_6691⟩ := q i
      obtain ⟨p, q, n, a1, a2⟩ := a
      exact ⟨p * p', q * q', by simp [n, n'], by simp only [map_mul, aeval_X, ← a1, ← aux_sym_8407]; ring, by simp only [map_mul, aeval_X, ← a2, ← aux_sym_6691]; ring⟩
  rw [e, mul_zero] at a
  exact (mul_eq_zero.1 (b.trans (h p a.symm))).resolve_left n
theorem aux_lem_26996 (ψ : MvPolynomial τ ℤ →+* A) (x : τ' → A) (f : MvPolynomial (τ' ⊕ τ) ℤ) :
    eval₂ ψ x (sumAlgEquiv ℤ τ' τ f) = aeval (Sum.elim x fun t => ψ (X t)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [← coe_eval₂Hom]
  | add p q a b => rw [map_add, eval₂_add, a, b, map_add]
  | mul_X p i a => rw [map_mul, eval₂_mul, a, map_mul]; rcases i with i | i <;> simp
theorem aux_sym_4865 [Algebra K L] {v : τ → K} {v' : τ → F} (h : AuxNs3351 v v') (u : aux_sym_2678 (N + 1) d → τ) {μ : aux_sym_2678 (N + 1) d} (e : ∑ i, (μ i : ℕ) = d)
    (o : v (u μ) = 1) {w : Fin (N + 1) → L} {w' : Fin (N + 1) → F} (G : ∀ P : AuxStruct153 N K, aeval w P = 0 → aux_decl_220 (v ∘ u) ∣ P)
    (z : eval w' (aux_decl_220 (v' ∘ u)) = 0) : AuxNs3351 (Sum.elim w (algebraMap K L ∘ v)) (Sum.elim w' v') := fun f q => by
  let ε : MvPolynomial τ ℤ →+* K := (aeval v : _ →ₐ[ℤ] K).toRingHom
  let π := Ideal.Quotient.mk (RingHom.ker ε)
  let φ : _ →+* F := Ideal.Quotient.lift (RingHom.ker ε) (aeval v' : _ →ₐ[ℤ] F).toRingHom h
  have a : ∀ t, ε.kerLift (π (X t)) = v t := fun t => aeval_X v t
  have b : ∀ t, φ (π (X t)) = v' t := fun t => aeval_X v' t
  obtain ⟨Q, c⟩ := aux_lem_12083 _ K ε.kerLift N (aux_decl_220 fun m => π (X (u m))) (MvPolynomial.map π (sumAlgEquiv ℤ _ _ f)) _ ε.kerLift_injective
    ((coeff_eq_of_sum_lem_4 _ e).trans (ε.kerLift_injective (by rw [a, o, map_one]))) (by
      rw [mvpoly_eq_of_ring_hom_lem_27, show ε.kerLift ∘ (fun m => π (X (u m))) = v ∘ u from funext fun m => a _]
      refine G _ ?_
      rw [aeval_def, eval₂_map, eval₂_map, aux_lem_26996, ← q]
      exact congrArg (fun t => aeval (Sum.elim w t) f) (funext fun t => congrArg (algebraMap K L) (a t)))
  have := congrArg (eval₂ φ w') c
  rw [eval₂_map, aux_lem_26996, eval₂_mul, ← eval_map, mvpoly_eq_of_ring_hom_lem_27, show φ ∘ (fun m => π (X (u m))) = v' ∘ u from funext fun m => b _, z, zero_mul] at this
  exact (congrArg (fun t => aeval (Sum.elim w' t) f) (funext b)).symm.trans this
theorem aux_sym_2931 (a b : τ') (f : τ → τ') : ∃ Y : Option (Option τ) → τ', Y none = a ∧ Y (some none) = b ∧ ∀ l, Y (some (some l)) = f l :=
  ⟨fun o => o.elim a fun o => o.elim b f, rfl, rfl, fun _ => rfl⟩
variable [Algebra K L]
theorem aux_lem_10074 {c : τ → L} (i : AlgebraicIndependent K c) (s : Set τ) {f : τ' → τ} (j : f.Injective) (h : ∀ a, f a ∉ s) :
    AlgebraicIndependent (algebraicClosure (adjoin K (c '' s)) L) (c ∘ f) :=
  (IntermediateField.algebraicIndependent_adjoin_iff.2 ((i.adjoin_of_disjoint (s := s) (t := sᶜ) disjoint_compl_right).comp
    (fun a => ⟨f a, h a⟩) fun _ _ e => j (congrArg Subtype.val e))).algebraicClosure
theorem aux_sym_196 [IsAlgClosed L] {y : Fin N → L} (i : AlgebraicIndependent K y) (u : aux_sym_2678 (N + 1) d → K) {μ : aux_sym_2678 (N + 1) d}
    (e : ∑ i, (μ i : ℕ) = d) (p : (μ 1 : ℕ) ≠ 0) (o : u μ = 1) : ∃ θ, aeval (Fin.cons θ y : Fin (N + 1) → L) (aux_decl_220 u) = 0 := by
  obtain ⟨θ, h⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (aeval y : _ →ₐ[K] L).toRingHom i (finSuccEquiv K N (aux_decl_220 u)) fun z => by
    have := finSuccEquiv_coeff_coeff (aux_sym_98 μ).tail.tail (aux_decl_220 u) ((aux_sym_98 μ).tail 0)
    rw [Finsupp.cons_tail, coeff_eq_of_sum_lem_4 _ e, o, Polynomial.coeff_eq_zero_of_degree_lt (z ▸ Nat.cast_pos.2 (Nat.pos_of_ne_zero p))] at this
    exact zero_ne_one this
  exact ⟨θ, (aux_lem_17061 _ _).symm.trans h⟩
theorem aux_decl_19 (K ι : Type) [Field K] : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra K L) (y : ι → L), IsTranscendenceBasis K y :=
  have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial ι K)) (nonZeroDivisors (MvPolynomial ι K))
  ⟨AlgebraicClosure (FractionRing (MvPolynomial ι K)), _, inferInstance, _, _,
    ((IsTranscendenceBasis.mvPolynomial ι K).algebraMap_comp (A := FractionRing (MvPolynomial ι K))).algebraMap_comp⟩
variable [CharZero L]
theorem aux_sym_971 [Finite τ] {y : τ → L} (i : AlgebraicIndependent ℚ y) {x : L} (h : aux_sym_9536 g y x) (m : ∀ t, ∃ a, algebraMap K L a = y t) :
    IsAlgebraic K x := by
  choose a m using m
  obtain rfl : y = algebraMap K L ∘ a := (funext m).symm
  obtain ⟨H, n, -, e⟩ := h
  refine ⟨(optionEquivLeft ℤ τ H).map (aeval a : _ →ₐ[ℤ] K).toRingHom, fun z => lead i n ?_, ?_⟩
  · rw [← aux_sym_5461, map_eq_zero]
    exact (Polynomial.coeff_map _ _).symm.trans (by rw [z]; rfl)
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← e, ← aeval_of_mvpoly_option_lem_5]
    exact congrArg (Polynomial.eval₂ · _ _) (RingHom.ext (aux_sym_5461 _ a))
def aux_sym_5892 (q N : ℕ) : Fin (N + 1) → Option (Fin q ⊕ Fin N) := Fin.cons none fun p => some (.inr p)
theorem aux_sym_242 {s q : ℕ} {c : Option (Fin q ⊕ Fin N) → L} {b : Fin s → L} (i : AlgebraicIndependent ℚ c)
    (a : ∀ l, aux_sym_9536 g (c ∘ fun t => some (.inl t)) (b l)) (u : aux_sym_2678 (N + 1) d → Fin s) {μ : aux_sym_2678 (N + 1) d} (e : ∑ i, (μ i : ℕ) = d)
    (z : eval (c ∘ aux_sym_5892 q N) (aux_decl_220 (b ∘ u)) = 0) : b (u μ) = 0 := by
  have m : ∀ l, b l ∈ algebraicClosure (adjoin ℚ (c '' Set.range fun t => some (.inl t))) L := fun l => mem_algebraicClosure_iff.2
    (aux_sym_971 (i.comp _ fun _ _ e => by simpa using e) (a l) fun t => ⟨⟨_, subset_adjoin _ _ ⟨_, ⟨t, rfl⟩, rfl⟩⟩, rfl⟩)
  have := algebraicIndependent_iff.1 (aux_lem_10074 i (Set.range fun t => some (.inl t)) (f := aux_sym_5892 q N) (Fin.cons_injective_iff.2 ⟨by simp, fun _ _ e => by
    simpa using e⟩) (Fin.cases (by simp [aux_sym_5892]) (by simp [aux_sym_5892]))) (aux_decl_220 fun m' => ⟨b (u m'), m _⟩) ((alg_hom_aeval_eq_lem_6 _ _).trans z)
  have o := coeff_eq_of_sum_lem_4 (fun m' => (⟨b (u m'), m _⟩ : algebraicClosure _ L)) e
  rw [this] at o
  simpa using congrArg Subtype.val o.symm
theorem aux_decl_53 {s q : ℕ} {β : Fin s → L} {S : Fin q → Fin s} (f : B.AuxStruct302 g (β ∘ S) β) (u : aux_sym_2678 (N + 1) d → Fin s) {μ : aux_sym_2678 (N + 1) d}
    (e : ∑ i, (μ i : ℕ) = d) (o : β (u μ) = 1) {w : Fin (N + 1) → L} (z : eval w (aux_decl_220 (β ∘ u)) = 0) (h : N ≤ g) (h' : d ≤ g) :
    aux_sym_9536 (T 11 g) (Sum.elim (β ∘ S) fun p : Fin N => w p.succ) (w 0) := by
  refine aux_sym_10828 ?_ (aux_decl_769 5 5 (C.aux_lem_4710 (a := T 5 g) (.add (j := 0) (.aux_decl_256 le_rfl) .aux_sym_373)))
  choose H H0 aux_sym_5258 aux_sym_9913 using f.2.2
  have c := f.2.1
  have t := aux_le_lem_4708 5 g
  have t' : 65536 ≤ T 5 g := aux_lem_30024 5 g
  have ub := aux_lem_19769 (τ := Option (Fin q ⊕ Fin N) ⊕ Fin s) (.inr ∘ u) (.inl ∘ aux_sym_5892 q N) h h'
  generalize T 5 g = G at t t' ub
  let ρ : Fin s → Option (Fin q) → Option (Fin q ⊕ Fin N) ⊕ Fin s := fun l o => o.elim (.inr l) fun t => .inl (some (.inl t))
  have k : ∀ (A : Type) [Field A] (c : Option (Fin q ⊕ Fin N) → A) (b : Fin s → A) l, aeval (Sum.elim c b) (rename (ρ l) (H l)) =
      aeval (fun o : Option (Fin q) => o.elim (b l) (c ∘ fun t => some (.inl t))) (H l) :=
    fun _ _ _ _ l => (aeval_rename _ _ _).trans (congrArg (aeval · (H l)) (funext (by rintro (_ | _) <;> rfl)))
  obtain ⟨Y, aux_sym_2778, y2, h_step_28263⟩ : ∃ Y : Option (Option (Fin s)) → MvPolynomial (Option (Fin q ⊕ Fin N) ⊕ Fin s) ℤ, Y none = X (.inr (u μ)) - 1 ∧
      Y (some none) = up (.inr ∘ u) (.inl ∘ aux_sym_5892 q N) ∧ ∀ l, Y (some (some l)) = rename (ρ l) (H l) :=
    aux_sym_2931 _ _ _
  obtain ⟨m, m0, aux_sym_9404, aux_sym_5495⟩ := B.rel _ _ _ G G Y (by omega) (by
      rintro (_ | _ | l)
      exacts [aux_sym_2778 ▸ aux_lem_8377 (aux_lem_2348 (aux_sym_768 _) aux_sym_8407) (by omega), y2 ▸ ub, h_step_28263 l ▸ aux_lem_8377 (aux_lem_31030 (aux_sym_5258 l) _) t]) (by
      rintro Ω _ _ c ⟨b, r⟩ i
      have := aux_sym_242 i (fun l => ⟨H l, H0 l, aux_sym_5258 l, by rw [← k, ← h_step_28263]; exact r _⟩) u e ((aeval_eval_eq_lem_5 (Sum.elim c b) (.inr ∘ u) (.inl ∘ aux_sym_5892 q N)).symm.trans (y2 ▸ r _))
      simpa [aux_sym_2778, this] using r none)
  refine ⟨m, m0, aux_sym_9404, aux_sym_5495 L _ ⟨β, ?_⟩⟩
  rintro (_ | _ | l)
  · simp [aux_sym_2778, o]
  · rw [y2, aeval_eval_eq_lem_5]
    exact Eq.trans (congrArg (eval · _) (funext (Fin.cases rfl fun _ => rfl))) z
  · rw [h_step_28263, k]; exact aux_sym_9913 l

end
end AuxNs3345.M.P
