import Proofs.NumberField.NumberFieldPlaceMvpoly133

noncomputable section
namespace aux_sym_5167.AuxNs108.AuxNs1882
open MvPolynomial aux_sym_5167.V
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

variable {k : Type} [CommRing k]

theorem aeval_eq_of_mvpoly_lem_60 {γ ι : Type} (c : γ → k) (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_636 c x P = aeval (Sum.elim c x) P := by
  rw [aux_sym_636, aeval_def, algebraMap_int_eq]
  rfl

theorem aeval_eq_of_mvpoly_lem_232 {σ τ : Type} (y : τ → k) (Φ : σ → MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ) :
    aeval y (aeval Φ P) = aeval (fun m => aeval y (Φ m)) P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem mvpoly_aeval_lem_20 {σ τ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R]
    (Φ : σ → MvPolynomial τ R)
    (P : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval Φ P) = ∑ m,
        aeval Φ (pderiv m P) * pderiv j (Φ m) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial τ R) z = C (z : R) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul,
        Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm]
    exact Finset.sum_congr rfl fun _ _ => by ring

section AuxNs5668
variable {γ ι : Type} [Fintype ι]

def mvpolySumDef_4 (c : γ → k) (x w : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : k :=
  ∑ l, aux_sym_636 c x (pderiv (.inr l) P) * w l

variable (c : γ → k) (x w : ι → k)

theorem eq_of_mvpoly_lem_70 (P Q : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolySumDef_4 c x w (P - Q) = mvpolySumDef_4 c x w P - mvpolySumDef_4 c x w Q := by
  simp [mvpolySumDef_4, sub_mul, Finset.sum_sub_distrib]

theorem mvpoly_eq_zero_lem_69 : mvpolySumDef_4 c x w (1 : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  simp [mvpolySumDef_4]

theorem mvpoly_eq_zero_lem_46 (g : γ) : mvpolySumDef_4 c x w (X (.inl g) : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  classical
  simp [mvpolySumDef_4, pderiv_X]

theorem mvpoly_aeval_eq_lem_115 [DecidableEq ι] (Q : MvPolynomial ι ℤ) :
    mvpolySumDef_4 c x w (rename .inr Q : MvPolynomial (γ ⊕ ι) ℤ) = ∑ l,
        aeval x (pderiv l Q) * w l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_rename Sum.inr_injective, aeval_eq_of_mvpoly_lem_60, aeval_rename]
  rfl

theorem mvpoly_aeval_eq_lem_34 {σ : Type} [Fintype σ] [DecidableEq σ] (Φ : σ → MvPolynomial (γ ⊕ ι) ℤ)
    (P : MvPolynomial σ ℤ) :
    mvpolySumDef_4 c x w (aeval Φ P) = ∑ m, aeval (fun n => aux_sym_636 c x (Φ n))
        (pderiv m P) * mvpolySumDef_4 c x w (Φ m) := by
  simp only [mvpolySumDef_4, mvpoly_aeval_lem_20, map_sum, map_mul, aeval_eq_of_mvpoly_lem_60, aeval_eq_of_mvpoly_lem_232,
      Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end AuxNs5668

section Substitution
variable {γ ι : Type} (c : γ → k)

theorem aux_sym_2151 (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval x (subst c P) =
    aux_sym_636 c x P := by
  rw [subst, aeval_eq_of_mvpoly_lem_60]
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, h]
    rcases m with g | l <;> simp

theorem mvpoly_lem_10 [DecidableEq ι] (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  rw [subst, subst]
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial ι k) z = C (z : k) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    rcases m with g | l'
    · simp [Derivation.leibniz, h, pderiv_X]
    · simp only [map_mul, aeval_X, Derivation.leibniz, h, pderiv_X, Pi.single_apply, Sum.elim_inr,
          smul_eq_mul,
        Sum.inr.injEq]
      split_ifs <;> simp

end Substitution

end aux_sym_5167.AuxNs108.AuxNs1882

end

noncomputable section
namespace aux_sym_5167.AuxNs108.AuxNs5160
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs108.AuxNs1882
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : AuxNs455 (Fin d) 0) (a : Fin d → k)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

abbrev finsetDef_145 : Type := {l : Fin d // l ∉ Finset.univ.map 𝓛.e}

abbrev aevalDef_26 : Type := {i : Fin N // aeval a (ξ i) ≠ 0}

instance : Fintype (aevalDef_26 a ξ) := Fintype.ofFinite _

abbrev AuxNs105 : Type := finsetDef_145 𝓛 ⊕ (Unit ⊕ aevalDef_26 a ξ)

abbrev aux_decl_128 : ℕ := Fintype.card (AuxNs105 𝓛 a ξ)

def aux_sym_329 : Fin (aux_decl_128 𝓛 a ξ) ≃ AuxNs105 𝓛 a ξ := (Fintype.equivFin _).symm

abbrev AuxNs985 : Type := Fin 𝓛.s ⊕ Fin (aux_decl_128 𝓛 a ξ)

variable {𝓛} in
def auxDef_6039 {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : Fin 𝓛.s := (Finset.mem_map.1 h).choose

variable {𝓛} in
theorem eq_of_finset_lem_307 {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : 𝓛.e (auxDef_6039 h) = l :=
  (Finset.mem_map.1 h).choose_spec.2

theorem aux_sym_10782 (j : Fin 𝓛.s) : 𝓛.e j ∈ Finset.univ.map 𝓛.e :=
  Finset.mem_map_of_mem _ (Finset.mem_univ j)

def shift (l : Fin d) : ℤ := by
  classical
  exact if a l = 0 then 1 else 0

theorem aux_ne_zero_lem_1006 (l : Fin d) : a l + shift a l ≠ 0 := by
  unfold shift
  split_ifs with h <;> simp [h]

theorem aux_le_lem_8672 (l : Fin d) : (shift a l).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

def mvpolyDef_57 (δ : AuxNs105 𝓛 a ξ) : MvPolynomial (AuxNs985 𝓛 a ξ) ℤ := X (.inr ((aux_sym_329 𝓛 a ξ).symm δ))

def aux_sym_271 (l : Fin d) : MvPolynomial (AuxNs985 𝓛 a ξ) ℤ :=
  if h : l ∈ Finset.univ.map 𝓛.e then X (.inl (auxDef_6039 h)) else mvpolyDef_57 𝓛 a ξ
      (.inl ⟨l, h⟩) - C (shift a l)

omit [Field k] in
theorem eq_of_finset_lem_374 (j : Fin 𝓛.s) (h : 𝓛.e j ∈ Finset.univ.map 𝓛.e) : auxDef_6039 h = j :=
  𝓛.e.injective (eq_of_finset_lem_307 h)

theorem aux_eq_lem_1527 (j : Fin 𝓛.s) : aux_sym_271 𝓛 a ξ (𝓛.e j) = X (.inl j) := by
  simp only [aux_sym_271, aux_sym_10782, ↓reduceDIte, eq_of_finset_lem_374]

theorem aux_lem_15641 (u : finsetDef_145 𝓛) : aux_sym_271 𝓛 a ξ u.1 =
    mvpolyDef_57 𝓛 a ξ (.inl u) - C (shift a u.1) := by
  simp only [aux_sym_271, u.2, ↓reduceDIte]

def lift (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) : MvPolynomial (𝓛.γ ⊕ AuxNs985 𝓛 a ξ) ℤ :=
  aeval (Sum.elim (fun g => X (.inl g)) fun l => rename .inr (aux_sym_271 𝓛 a ξ l)) P

def aux_sym_2690 : AuxNs105 𝓛 a ξ → MvPolynomial (𝓛.γ ⊕ AuxNs985 𝓛 a ξ) ℤ
  | .inl u => lift 𝓛 a ξ (𝓛.R u.1)
  | .inr (.inl _) => rename .inr (mvpolyDef_57 𝓛 a ξ (.inr (.inl ()))) - 1
  | .inr (.inr z) => rename .inr (mvpolyDef_57 𝓛 a ξ (.inr (.inr z))) - lift 𝓛 a ξ
                       (rename .inr (ξ z.1))

def aux_sym_2671 : AuxNs455 (Fin 𝓛.s) (aux_decl_128 𝓛 a ξ) where
  γ := 𝓛.γ
  c := 𝓛.c
  s := 𝓛.s
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := fun j => aux_sym_2690 𝓛 a ξ (aux_sym_329 𝓛 a ξ j)

def aevalDef_19 : AuxNs105 𝓛 a ξ → k
  | .inl u => a u.1 + shift a u.1
  | .inr (.inl _) => 1
  | .inr (.inr z) => aeval a (ξ z.1)

def aux_sym_296 : AuxNs985 𝓛 a ξ → k := Sum.elim (a ∘ 𝓛.e) fun j => aevalDef_19 𝓛 a ξ (aux_sym_329 𝓛 a ξ j)

def mvpolyMatrixAevalDef_2 (v : Matrix (Fin 𝓛.s) (Fin d) k) (i : Fin 𝓛.s) : AuxNs105 𝓛 a ξ → k
  | .inl u => v i u.1
  | .inr (.inl _) => 0
  | .inr (.inr z) => ∑ l, aeval a (pderiv l (ξ z.1)) * v i l

def aux_decl_207 (v : Matrix (Fin 𝓛.s) (Fin d) k) : Matrix (Fin 𝓛.s) (AuxNs985 𝓛 a ξ) k :=
  fun i => Sum.elim (fun j => if i = j then 1 else 0) fun j => mvpolyMatrixAevalDef_2 𝓛 a ξ v i (aux_sym_329 𝓛 a ξ j)

theorem aeval_lem_53 (δ : AuxNs105 𝓛 a ξ) : aeval (aux_sym_296 𝓛 a ξ) (mvpolyDef_57 𝓛 a ξ δ) =
    aevalDef_19 𝓛 a ξ δ := by
  simp [mvpolyDef_57, aux_sym_296]

theorem aeval_eq_lem_44 (l : Fin d) : aeval (aux_sym_296 𝓛 a ξ) (aux_sym_271 𝓛 a ξ l) = a l := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · simp only [aux_sym_271, h, ↓reduceDIte]
    simp [aux_sym_296, eq_of_finset_lem_307 h]
  · rw [aux_lem_15641 𝓛 a ξ ⟨l, h⟩, map_sub, aeval_lem_53]
    simp [aevalDef_19]

theorem mvpoly_aeval_lem_42 (c : 𝓛.γ → k) :
    (fun m => aeval (Sum.elim c (aux_sym_296 𝓛 a ξ))
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (aux_sym_271 𝓛 a ξ l)) m :
          MvPolynomial _ ℤ)) =
      Sum.elim c a := by
  funext m
  rcases m with g | l
  · simp
  · simp only [Sum.elim_inr, aeval_rename]
    exact aeval_eq_lem_44 𝓛 a ξ l

theorem eq_of_mvpoly_lem_66 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    aux_sym_636 c (aux_sym_296 𝓛 a ξ) (lift 𝓛 a ξ P) = aux_sym_636 c a P := by
  rw [aeval_eq_of_mvpoly_lem_60, aeval_eq_of_mvpoly_lem_60, lift, aeval_eq_of_mvpoly_lem_232, mvpoly_aeval_lem_42]

variable {𝓛 a}

theorem aux_eq_zero_lem_1759 (c : 𝓛.γ → k) (hS : auxDef_13735 𝓛 c a) (δ : AuxNs105 𝓛 a ξ) :
    aux_sym_636 c (aux_sym_296 𝓛 a ξ) (aux_sym_2690 𝓛 a ξ δ) = 0 := by
  rcases δ with u | _ | z
  · rw [aux_sym_2690, eq_of_mvpoly_lem_66, ← aux_sym_2151]
    exact hS.1 u.1 u.2
  · simp [aux_sym_2690, aeval_eq_of_mvpoly_lem_60, aeval_rename, aeval_lem_53, aevalDef_19]
  · rw [aux_sym_2690, map_sub, eq_of_mvpoly_lem_66, aeval_eq_of_mvpoly_lem_60, aeval_eq_of_mvpoly_lem_60, aeval_rename, aeval_rename]
    simp [Function.comp_def, aeval_lem_53, aevalDef_19]

theorem aux_ne_zero_lem_1156 (ha : ∀ i, a (𝓛.e i) ≠ 0) (l : AuxNs985 𝓛 a ξ) : aux_sym_296 𝓛 a ξ l ≠ 0 := by
  rcases l with j | j
  · exact ha j
  · simp only [aux_sym_296, Sum.elim_inr]
    rcases aux_sym_329 𝓛 a ξ j with u | _ | z
    · exact aux_ne_zero_lem_1006 a u.1
    · exact one_ne_zero
    · exact z.2

end aux_sym_5167.AuxNs108.AuxNs5160

end
