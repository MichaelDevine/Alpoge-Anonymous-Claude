module
public import Proofs.MvPolynomial.MvpolyIdealLocalization3
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq6
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 aux_sym_5167.AuxStruct51 aux_sym_5167.aux_sym_6953 Fintype
open scoped Nat

variable {g : ℕ}

section Laws

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

private theorem mvpoly_lem_163 {σ : Type} {g : ℕ} (m : ℕ) (hm : m ≤ 2 ^ g) :
    aux_sym_388 g (C (m : ℤ) : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.2.2.1 m (by simpa using hm)

private theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  simpa using mvpoly_lem_163 (σ := σ) (g := g) 1 Nat.one_le_two_pow

private theorem of_mvpoly_lem_243 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem of_mvpoly_lem_17 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (k : ℕ) :
    aux_sym_388 (k * g) (P ^ k) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem card_sum_of_mvpoly_lem_5 {σ τ : Type} {g : ℕ} (S : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ j ∈ S, aux_sym_388 g (f j)) : aux_sym_388 (g + S.card) (∑ j ∈ S, f j) :=
  ((aux_lem_31905 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 S f hf).1

private theorem det_card_of_mvpoly_lem_3 {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ a b, aux_sym_388 g (M a b)) :
    aux_sym_388 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (aux_lem_31905 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : aux_sym_9536 g y x)
    (hle : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨P, hP, hb, he⟩ := h
  exact ⟨P, hP, aux_sym_6714 hle hb, he⟩

private theorem aeval_of_mvpoly_lem_11 {R S Λ : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : Λ → R)
    (P : MvPolynomial Λ ℤ) : f (aeval w P) = aeval (fun l => f (w l)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp => simp [hp]

end Laws

section AuxNs896

variable {G : ℕ → ℕ} (hG : aux_sym_8606 G) (s : ℕ)
include hG

private theorem aux_le_lem_2773 {i x : ℕ} (h : x ≤ (G^[i] s + 2) ^ (G^[i] s + 2)) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact h.trans (hG.2 _)

private theorem aux_le_lem_5421 {i j : ℕ} (hij : i ≤ j) : G^[i] s ≤ G^[j] s := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans (aux_le_lem_2773 hG s ?_)
    exact (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by omega) _)

private theorem aux_le_lem_11 {i j x : ℕ} (hx : x ≤ G^[i] s) (hij : i ≤ j) : x ≤ G^[j] s :=
  hx.trans (aux_le_lem_5421 hG s hij)

private theorem aux_le_lem_5100 {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x ^ y ≤ G^[i + 1] s :=
  aux_le_lem_2773 hG s ((Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem aux_le_lem_3184 {i x : ℕ} (hx : x ≤ (G^[i] s + 2) ^ 2) : x ≤ G^[i + 1] s :=
  aux_le_lem_2773 hG s (hx.trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem aux_le_lem_9459 {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x + y ≤ G^[i + 1] s :=
  aux_le_lem_3184 hG s (by nlinarith)

private theorem aux_le_lem_5201 {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x * y ≤ G^[i + 1] s :=
  aux_le_lem_3184 hG s (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))

private theorem aux_le_lem_10463 {i x : ℕ} (hx : x ≤ G^[i] s) : x ! ≤ G^[i + 1] s :=
  (Nat.factorial_le_pow x).trans (aux_le_lem_5100 hG s hx hx)

private theorem aux_le_lem_6621 {i : ℕ} (hi : 1 ≤ i) : 2 ≤ G^[i] s := by
  refine aux_le_lem_11 hG s (i := 1) ?_ hi
  rw [Function.iterate_one]
  exact (Nat.le_add_left 2 s).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 s))

end AuxNs896

section ringHomDef_176

private theorem matrix_det_eq_of_lin_indep_lem {B B' J C : Type} [CommRing B] [CommRing B'] [Algebra ℚ B'] [Algebra B B']
    [Finite C] (v : J → C → B) {r N₀ : ℕ} (hN₀ : 0 < N₀)
    (h : ∀ (A : Type) [Field A] (x : B →+* A), (N₀ : A) ≠ 0 →
      ∃ β : Fin r → J, LinearIndependent A fun b j => x (v (β b) j)) :
    Ideal.span (Set.range fun p : (Fin r → J) × (Fin r → C) =>
      algebraMap B B' (Matrix.of fun a b => v (p.1 b) (p.2 a)).det) = ⊤ := by
  classical
  by_contra aux_sym_8036
  obtain ⟨𝔪, h_step_53203, hle⟩ := Ideal.exists_le_maximal _ aux_sym_8036
  let x : B →+* 𝔪.ResidueField := (algebraMap B' 𝔪.ResidueField).comp (algebraMap B B')
  have hN : (N₀ : 𝔪.ResidueField) ≠ 0 := by
    rw [← map_natCast ((algebraMap B' 𝔪.ResidueField).comp (algebraMap ℚ B')) N₀]
    exact (map_ne_zero _).mpr (by exact_mod_cast hN₀.ne')
  obtain ⟨β, hβ⟩ := h _ x hN
  obtain ⟨γ, hγ⟩ := det_ne_zero_lem_26 (fun b j => x (v (β b) j)) hβ
  apply hγ
  have hmem : algebraMap B B' (Matrix.of fun a b => v (β b) (γ a)).det ∈ 𝔪 :=
    hle (Ideal.subset_span ⟨(β, γ), rfl⟩)
  have h0 := (Ideal.algebraMap_residueField_eq_zero (I := 𝔪)).mpr hmem
  rw [← RingHom.comp_apply, RingHom.map_det] at h0
  exact h0

private theorem lin_indep_of_matrix_det_lem_4 {B A J C : Type} [CommRing B] [Field A] (x : B →+* A)
    (v : J → C → B) {r : ℕ} (β : Fin r → J) (γ : Fin r → C)
    (h : x (Matrix.of fun a b => v (β b) (γ a)).det ≠ 0) :
    LinearIndependent A fun b j => x (v (β b) j) := by
  rw [RingHom.map_det] at h
  have hcols := Matrix.linearIndependent_cols_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  refine LinearIndependent.of_comp (LinearMap.funLeft A A γ) ?_
  have e : (LinearMap.funLeft A A γ) ∘ (fun b j => x (v (β b) j)) =
      fun b => Matrix.transpose (x.mapMatrix (Matrix.of fun a b => v (β b) (γ a))) b := by
    funext b a
    rfl
  rw [e]
  exact hcols

end ringHomDef_176

section Hull

variable {R K Λ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] (w : Λ → R) (h : R)

private abbrev algHomOptionDef_5 : Option Λ → K := fun o => o.elim (algebraMap R K h)⁻¹ fun l => algebraMap R K (w l)

private theorem alg_hom_mem_of_mvpoly_aeval_lem (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R))
    (a : R) :
    algebraMap R K a ∈ subalgebraDef_35 (algHomOptionDef_5 (K := K) w h) := by
  obtain ⟨P, rfl⟩ := hw a
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p l hp =>
    simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self (f := algHomOptionDef_5 (K := K) w h) (some l)))

private theorem alg_hom_mem_lem_7 {N : ℕ} {d : R} (hd : algebraMap R K d = N * algebraMap R K h) :
    (algebraMap R K d)⁻¹ ∈ subalgebraDef_35 (algHomOptionDef_5 (K := K) w h) := by
  rw [hd, mul_inv, ← map_natCast (algebraMap ℚ K), ← map_inv₀]
  exact mul_mem (Subalgebra.algebraMap_mem _ _)
    (Algebra.subset_adjoin (Set.mem_range_self (f := algHomOptionDef_5 (K := K) w h) none))

private theorem mem_of_mvpoly_alg_hom_lem_2 (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R))
    {N : ℕ} {d : R} (hd : algebraMap R K d = N * algebraMap R K h) (z : auxDef_3188 (aux_decl_45 K d) K) :
    (z : K) ∈ subalgebraDef_35 (algHomOptionDef_5 (K := K) w h) := by
  have hB : ∀ b : aux_decl_45 K d, (b : K) ∈ subalgebraDef_35 (algHomOptionDef_5 (K := K) w h) := by
    rintro ⟨b, hb⟩
    change b ∈ _
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact alg_hom_mem_lem_7 w h hd
    | algebraMap a => exact alg_hom_mem_of_mvpoly_aeval_lem w h hw a
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨z, hz⟩ := z
  change z ∈ _
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    change ((m : K))⁻¹ ∈ _
    rw [← map_natCast (algebraMap ℚ K), ← map_inv₀]
    exact Subalgebra.algebraMap_mem _ _
  | algebraMap b => exact hB b
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end Hull

theorem lin_indep_ring_hom_ne_zero_of_measure_lem {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hA : auxDef_3832 G) {s : ℕ}
    (aux_sym_2965 : auxDef_11311 s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, aux_sym_388 s (H i)) (h_step_8519 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (aux_sym_6804 : 0 < N) (hN : (G^[10] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (hN' : N ∣ (G^[25] s)!) (i : κ) {ν : Type} [Fintype ν] (hgs : g ≤ s) (hν : Fintype.card ν ≤ s)
    (P : AuxNs1344 (aux_decl_45 K (D i)) ν g y)
    (P' : AuxNs1344 (auxDef_3188 (aux_decl_45 K (D i)) K) ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f)
    (hc : P'.fld_1612 = P.fld_1612) (aux_sym_6589 : P'.volume = P.volume) (c₀ : ι) (hf : P'.kaehlerDerivSumDef c₀)
    [LinearOrder ι] (h_step_27032 : auxDef_2636 (auxDef_3188 (aux_decl_45 K (D i)) K) y)
    (hg' : mvpolyAevalDef_39 (auxDef_3188 (aux_decl_45 K (D i)) K) y)
    (h_step_6366 : ∀ 𝔪 : Ideal (auxDef_3188 (aux_decl_45 K (D i)) K), 𝔪.IsMaximal →
      ∃ s' : Algebra.adjoin (auxDef_3188 (aux_decl_45 K (D i)) K) (Set.range y) →ₐ[auxDef_3188 (aux_decl_45 K (D i)) K]
        auxDef_3188 (aux_decl_45 K (D i)) K, s' ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (h_step_17180 : ∀ (B' : Type) [CommRing B'] [Algebra (aux_decl_45 K (D i)) B'] (q m : ℕ), G^[20] s ≤ m →
      AuxNs41.AuxNs5088 (AuxNs41.mvpolyLinearMapIdealDef (RingHom.ker (aeval (R := aux_decl_45 K (D i)) y)) (Unit →₀ B'))
      (AuxNs41.mvpolySubmoduleLinearMapDef (RingHom.ker (aeval (R := aux_decl_45 K (D i)) y)) (Unit →₀ B')) q m)
    (hp : Module.Projective (aux_decl_45 K (D i)) (aux_sym_2433 (aux_decl_45 K (D i)) y (G^[20] s))) {r L : ℕ}
    (hr : Module.finrank (aux_decl_45 K (D i)) (aux_sym_2433 (aux_decl_45 K (D i)) y (G^[20] s)) = r + 1)
    (l : Fin L → aux_sym_2433 (aux_decl_45 K (D i)) y ((G^[20] s) + 2) →ₗ[aux_decl_45 K (D i)] aux_decl_45 K (D i))
    (V : Fin L → (Fin ((G^[20] s) + 2) → ι) → MvPolynomial Λ ℤ) (h_step_3799 : L ≤ G^[40] s)
    (hVs : ∀ j γ, aux_sym_388 (G^[40] s) (V j γ))
    (h_step_54298 : ∀ j γ, l j ⟨aux_sym_4545 y γ, aux_sym_4486 _ _ _⟩ = algebraMap R (aux_decl_45 K (D i)) (aeval w (V j γ)))
    (hsplit : ∃ t : Fin L → aux_sym_2433 (aux_decl_45 K (D i)) y ((G^[20] s) + 2), ∀ u, u = ∑ j, l j u • t j)
    (h_step_16375 : ∀ (E : Fin g → ν) (j : Fin g) (β : Fin (G^[20] s) → ι), ∃ (C : (Fin ((G^[20] s) + 2) → ι) → MvPolynomial Λ ℤ)
      (e m' : ℕ), (∀ γ, aux_sym_388 (G^[30] s) (C γ)) ∧ e ≤ G^[30] s ∧ 0 < m' ∧ m' ∣ (G^[10] s)! ∧
      algebraMap R K ((m' : R) * aeval w (H i)) ^ e *
        (y c₀ ^ ((G^[20] s) + 2) * P.field E j (aux_sym_4545 y β / y c₀ ^ (G^[20] s))) =
        ∑ γ, algebraMap R K (aeval w (C γ)) * aux_sym_4545 y γ) :
    ∃ aux_sym_8494 : ℕ, 0 < aux_sym_8494 ∧ aux_sym_8494 ∣ (G^[60] s)! ∧ ∀ (A : Type) [Field A] (x : aux_decl_45 K (D i) →+* A), (aux_sym_8494 : A) ≠ 0 →
      ∃ β : Fin r → Fin (G^[20] s) → ι, LinearIndependent A fun b (j : (Fin g → ν) × Fin g × Fin L) => x (l j.2.2
        ⟨_, P.aux_mem_lem_2168 hy j.1 j.2.1 c₀ (aux_sym_4486 _ y (β b))⟩) := by
  classical
  obtain ⟨τ, _, yb, hind, hτ, hcard, hsize⟩ := aux_sym_2965
  rw [Fintype.card_sum] at hcard
  have h_step_27906 : IsDomain R := hinj.isDomain _
  have hHK : algebraMap R K (aeval w (H i)) ≠ 0 := fun h0 => h_step_8519 i (hinj (by rw [h0, map_zero]))
  have aux_sym_1206 : (N : K) ≠ 0 := by exact_mod_cast aux_sym_6804.ne'
  have h_step_41128 : algebraMap R K (D i) = N * algebraMap R K (aeval w (H i)) := by rw [hD, map_mul, map_natCast]
  have hD0 : D i ≠ 0 := fun h0 => mul_ne_zero aux_sym_1206 hHK (by rw [← h_step_41128, h0, map_zero])
  have : IsNoetherianRing R := isNoetherianRing_of_surjective _ _ (aeval w).toRingHom hw
  have : IsLocalization.Away (D i) (aux_decl_45 K (D i)) := aux_lem_14040 hinj hD0
  have : IsNoetherianRing (aux_decl_45 K (D i)) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (D i)) _ inferInstance
  obtain ⟨N₀, hN₀, h_step_47205⟩ := lin_indep_ring_hom_ne_zero_of_measure_lem_3 hy P P' hd hc aux_sym_6589 c₀ hf h_step_27032 hg' h_step_6366 (n₀ := G^[20] s)
    (fun B' _ _ q m hm => ring_hom_aeval_lem_2 y (fun B'' _ _ => h_step_17180 B'' q m hm) B') le_rfl hp hr l hsplit
  set val : (Fin (G^[20] s) → ι) → (Fin g → ν) × Fin g × Fin L → aux_decl_45 K (D i) := fun β j => l j.2.2
    ⟨_, P.aux_mem_lem_2168 hy j.1 j.2.1 c₀ (aux_sym_4486 _ y β)⟩ with aux_sym_1515
  have htop := matrix_det_eq_of_lin_indep_lem (B' := auxDef_3188 (aux_decl_45 K (D i)) K) val hN₀ h_step_47205
  obtain ⟨c, hc1⟩ := Ideal.mem_span_range_iff_exists_fun.mp (htop ▸ Submodule.mem_top :
    (1 : auxDef_3188 (aux_decl_45 K (D i)) K) ∈ _)
  choose aux_sym_2554 e m' hC he h_step_12747 hm' heq using h_step_16375
  have hentry : ∀ β (j : (Fin g → ν) × Fin g × Fin L),
      algebraMap R (aux_decl_45 K (D i)) ((m' j.1 j.2.1 β : R) * aeval w (H i)) ^ e j.1 j.2.1 β * val β j =
        ∑ γ, algebraMap R (aux_decl_45 K (D i)) (aeval w (aux_sym_2554 j.1 j.2.1 β γ)) *
          algebraMap R (aux_decl_45 K (D i)) (aeval w (V j.2.2 γ)) := by
    intro β j
    have hpc : algebraMap R (aux_decl_45 K (D i)) ((m' j.1 j.2.1 β : R) * aeval w (H i)) ^ e j.1 j.2.1 β •
        (⟨_, P.aux_mem_lem_2168 hy j.1 j.2.1 c₀ (aux_sym_4486 _ y β)⟩ :
          aux_sym_2433 (aux_decl_45 K (D i)) y (G^[20] s + 2)) =
        ∑ γ, algebraMap R (aux_decl_45 K (D i)) (aeval w (aux_sym_2554 j.1 j.2.1 β γ)) •
          (⟨aux_sym_4545 y γ, aux_sym_4486 _ _ _⟩ : aux_sym_2433 (aux_decl_45 K (D i)) y (G^[20] s + 2)) := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_sum]
      simp only [Submodule.coe_smul, Algebra.smul_def, map_pow]
      exact heq j.1 j.2.1 β
    have := congrArg (l j.2.2) hpc
    simp only [map_smul, map_sum, h_step_54298, smul_eq_mul] at this
    exact this
  let aux_sym_3334 : MvPolynomial Λ ℤ := MvPolynomial.C (((G^[10] s)! : ℕ) : ℤ) * H i
  let Q : (Fin (G^[20] s) → ι) → (Fin g → ν) × Fin g × Fin L → MvPolynomial Λ ℤ := fun β j =>
    aux_sym_3334 ^ (G^[30] s - e j.1 j.2.1 β) * MvPolynomial.C ((((G^[10] s)! / m' j.1 j.2.1 β : ℕ) : ℤ) ^ e j.1 j.2.1 β) *
      ∑ γ, aux_sym_2554 j.1 j.2.1 β γ * V j.2.2 γ
  have hQ : ∀ β j, algebraMap R (aux_decl_45 K (D i)) (aeval w aux_sym_3334) ^ G^[30] s * val β j =
      algebraMap R (aux_decl_45 K (D i)) (aeval w (Q β j)) := by
    intro β j
    obtain ⟨q, hq⟩ := hm' j.1 j.2.1 β
    obtain ⟨k, hk⟩ : ∃ k, G^[30] s = k + e j.1 j.2.1 β := ⟨_, (Nat.sub_add_cancel (he _ _ _)).symm⟩
    have aux_sym_2075 : (G^[10] s)! / m' j.1 j.2.1 β = q := by rw [hq, Nat.mul_div_cancel_left _ (h_step_12747 _ _ _)]
    have h1 := hentry β j
    simp only [Q, aux_sym_3334]
    rw [aux_sym_2075, hk, Nat.add_sub_cancel, hq]
    simp only [map_mul, map_pow, map_sum, Nat.cast_mul, map_natCast] at h1 ⊢
    linear_combination ((((m' j.1 j.2.1 β : ℕ) : aux_decl_45 K (D i)) * (q : aux_decl_45 K (D i)) *
      algebraMap R (aux_decl_45 K (D i)) (aeval w (H i))) ^ k * (q : aux_decl_45 K (D i)) ^ e j.1 j.2.1 β) * h1
  let h_step_774 := (Fin r → Fin (G^[20] s) → ι) × (Fin r → (Fin g → ν) × Fin g × Fin L)
  let minor : h_step_774 → aux_decl_45 K (D i) := fun p => (Matrix.of fun a b => val (p.1 b) (p.2 a)).det
  let h_step_25202 : h_step_774 → MvPolynomial Λ ℤ := fun p => (Matrix.of fun a b => Q (p.1 b) (p.2 a)).det
  have h_step_19501 : ∀ p, algebraMap R (aux_decl_45 K (D i)) (aeval w aux_sym_3334) ^ (G^[30] s * r) * minor p =
      algebraMap R (aux_decl_45 K (D i)) (aeval w (h_step_25202 p)) := by
    intro p
    have e1 : ((algebraMap R (aux_decl_45 K (D i))).comp (aeval w).toRingHom).mapMatrix
        (Matrix.of fun a b => Q (p.1 b) (p.2 a)) =
        (algebraMap R (aux_decl_45 K (D i)) (aeval w aux_sym_3334) ^ G^[30] s) • Matrix.of fun a b => val (p.1 b) (p.2 a) := by
      refine Matrix.ext fun a b => ?_
      exact (hQ (p.1 b) (p.2 a)).symm
    have e2 := congrArg Matrix.det e1
    rw [← RingHom.map_det, Matrix.det_smul, Fintype.card_fin, ← pow_mul] at e2
    exact e2.symm
  have hΛ : Fintype.card Λ ≤ s := by omega
  have hι : Fintype.card ι ≤ s := by omega
  have h_step_40115 : ∀ l', aux_sym_9536 s yb (algebraMap R K (w l')) := fun l' => hsize (Sum.inl l')
  have aux_sym_8683 := hA.1.1.2.1
  have h_step_47077 := hA.2.2.2.1
  have h_step_48368 : r + 1 ≤ Fintype.card ι ^ G^[20] s := by
    have hpc : aux_sym_2433 (aux_decl_45 K (D i)) y (G^[20] s) =
        Submodule.span (aux_decl_45 K (D i)) (Set.range fun β : Fin (G^[20] s) → ι => aux_sym_4545 y β) :=
      le_antisymm (submodule_le_lem_19 y _)
        (Submodule.span_le.mpr (by rintro _ ⟨β, rfl⟩; exact aux_sym_4486 _ y β))
    rw [← hr, hpc]
    exact (finrank_range_le_card (R := aux_decl_45 K (D i)) fun β : Fin (G^[20] s) → ι => aux_sym_4545 y β).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  set aux_sym_883 := G^[30] s * ((G^[10] s)! + s) + (G^[10] s)! ^ G^[30] s +
    (G^[30] s + G^[40] s + Fintype.card (Fin (G^[20] s + 2) → ι)) with h_step_16691
  have h_step_37627 : aux_sym_388 ((G^[10] s)! + s) aux_sym_3334 :=
    of_mvpoly_lem_243 (mvpoly_lem_163 _ Nat.lt_two_pow_self.le) (hH i)
  have hQb : ∀ β j, aux_sym_388 aux_sym_883 (Q β j) := by
    intro β j
    have h1 := aux_sym_6714 (Nat.mul_le_mul_right _ (Nat.sub_le (G^[30] s) (e j.1 j.2.1 β)))
      (of_mvpoly_lem_17 h_step_37627 (G^[30] s - e j.1 j.2.1 β))
    have h2 : aux_sym_388 ((G^[10] s)! ^ G^[30] s)
        (MvPolynomial.C ((((G^[10] s)! / m' j.1 j.2.1 β : ℕ) : ℤ) ^ e j.1 j.2.1 β) : MvPolynomial Λ ℤ) := by
      have hle : ((G^[10] s)! / m' j.1 j.2.1 β) ^ e j.1 j.2.1 β ≤ 2 ^ ((G^[10] s)! ^ G^[30] s) :=
        ((Nat.pow_le_pow_left (Nat.div_le_self _ _) _).trans
          (Nat.pow_le_pow_right (Nat.factorial_pos _) (he _ _ _))).trans Nat.lt_two_pow_self.le
      have := mvpoly_lem_163 (σ := Λ) _ hle
      rwa [Nat.cast_pow] at this
    have h3 := card_sum_of_mvpoly_lem_5 Finset.univ (fun γ => aux_sym_2554 j.1 j.2.1 β γ * V j.2.2 γ)
      (fun γ _ => of_mvpoly_lem_243 (hC j.1 j.2.1 β γ) (hVs j.2.2 γ))
    rw [Finset.card_univ] at h3
    exact of_mvpoly_lem_243 (of_mvpoly_lem_243 h1 h2) h3
  set aux_sym_10943 := r * (aux_sym_883 + r) + s with h_step_13826
  have h_step_6898 : ∀ p, aux_sym_388 aux_sym_10943 (h_step_25202 p) := fun p => by
    have := det_card_of_mvpoly_lem_3 (Matrix.of fun a b => Q (p.1 b) (p.2 a)) fun a b => hQb _ _
    rw [Fintype.card_fin] at this
    exact aux_sym_6714 (Nat.le_add_right _ _) this
  let E : AuxNs1828 := AuxNs1828.mk K τ yb hind
  have h_step_12157 : s ≤ aux_sym_10943 := Nat.le_add_left _ _
  have h_step_8084 : ∀ p, aux_sym_9536 (G aux_sym_10943) yb (aeval (fun l' => algebraMap R K (w l')) (h_step_25202 p)) := fun p =>
    (aux_sym_8683 E aux_sym_10943 Λ).1 (fun l' => algebraMap R K (w l')) _ (fun l' => aux_sym_10705 (h_step_40115 l') h_step_12157)
      ⟨h_step_25202 p, 1, h_step_6898 p, aux_sym_413 aux_sym_10943, by simp, by simp⟩
  have h_step_9457 : aeval (fun l' => algebraMap R K (w l')) (H i) = algebraMap R K (aeval w (H i)) :=
    (aeval_of_mvpoly_lem_11 _ _ _).symm
  have h_step_39003 : aux_sym_9536 (G s) yb (algebraMap R K (aeval w (H i)))⁻¹ :=
    (aux_sym_8683 E s Λ).1 (fun l' => algebraMap R K (w l')) _ h_step_40115
      ⟨1, H i, aux_sym_413 s, hH i, by rw [h_step_9457]; exact hHK, by rw [h_step_9457, mul_inv_cancel₀ hHK, map_one]⟩
  have h_step_30874 : aux_sym_9536 (G s) yb (1 : K) :=
    (aux_sym_8683 E s Λ).1 (fun l' => algebraMap R K (w l')) _ h_step_40115
      ⟨1, 1, aux_sym_413 s, aux_sym_413 s, by simp, by simp⟩
  set g' := G aux_sym_10943 + G s + Fintype.card h_step_774 + s + 1 with hg'
  have h_step_22058 : s ≤ G s := (Nat.le_add_right s 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 s))
  have h_step_53268 : algebraMap R K (aeval w aux_sym_3334) = ((G^[10] s)! : ℕ) * algebraMap R K (aeval w (H i)) := by
    simp [aux_sym_3334]
  have h_step_52601 : algebraMap R K (aeval w aux_sym_3334) ≠ 0 := by
    rw [h_step_53268]
    exact mul_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne') hHK
  have h_step_6579 : ∀ p, aeval (fun l' => algebraMap R K (w l')) (h_step_25202 p) =
      algebraMap R K (aeval w aux_sym_3334) ^ (G^[30] s * r) * (minor p : K) := by
    intro p
    rw [← aeval_of_mvpoly_lem_11, show algebraMap R K (aeval w (h_step_25202 p)) =
      ((algebraMap R (aux_decl_45 K (D i)) (aeval w (h_step_25202 p)) : aux_decl_45 K (D i)) : K) from rfl, ← h_step_19501 p]
    rfl
  have h_step_55273 : ∑ p, (c p : K) * (minor p : K) = 1 := by
    have := congrArg (fun z : auxDef_3188 (aux_decl_45 K (D i)) K => (z : K)) hc1
    simpa using this
  obtain ⟨aux_sym_8494, a, h_step_30082, h_step_36730, -, h_step_39738⟩ := h_step_47077 E g' (Option Λ) h_step_774 Unit
    (algHomOptionDef_5 (K := K) w (aeval w (H i))) (fun q => aeval (fun l' => algebraMap R K (w l')) (h_step_25202 q.1))
    (fun _ => (1 : K))
    ⟨hτ.trans (by omega), by simp [Fintype.card_option]; omega, fun o => by
      cases o with
      | none => exact aux_sym_10705 h_step_39003 (by omega)
      | some l' => exact aux_sym_10705 (h_step_40115 l') (by omega)⟩
    ⟨hτ.trans (by omega), by simp; omega, fun q => aux_sym_10705 (h_step_8084 q.1) (by omega)⟩
    ⟨hτ.trans (by omega), by simp; omega, fun _ => aux_sym_10705 h_step_30874 (by omega)⟩ (by omega)
    ⟨fun p => ⟨(c p : K) * (algebraMap R K (aeval w aux_sym_3334) ^ (G^[30] s * r))⁻¹,
      mul_mem (mem_of_mvpoly_alg_hom_lem_2 w _ hw h_step_41128 (c p))
        (by rw [← inv_pow]; exact pow_mem (alg_hom_mem_lem_7 w _ h_step_53268) _)⟩, fun _ => by
      simp only [h_step_6579]
      rw [← h_step_55273]
      refine Finset.sum_congr rfl fun p _ => ?_
      field_simp⟩
  have h_step_21305 : g' ≤ G^[51] s := by
    have L' := fun {i j x : ℕ} (hx : x ≤ G^[i] s) (hij : i ≤ j) => aux_le_lem_11 hG s hx hij
    have hs0 : s ≤ G^[0] s := le_rfl
    have aux_sym_7333 : (G^[10] s)! ≤ G^[11] s := aux_le_lem_10463 hG s le_rfl
    have h_step_234 : (G^[10] s)! + s ≤ G^[12] s := aux_le_lem_9459 hG s aux_sym_7333 (L' hs0 (by norm_num))
    have hA1 : G^[30] s * ((G^[10] s)! + s) + (G^[10] s)! ^ G^[30] s ≤ G^[32] s :=
      aux_le_lem_9459 hG s (aux_le_lem_5201 hG s le_rfl (L' h_step_234 (by norm_num)))
        (aux_le_lem_5100 hG s (L' aux_sym_7333 (by norm_num)) le_rfl)
    have hn2 : G^[20] s + 2 ≤ G^[21] s := aux_le_lem_9459 hG s le_rfl (aux_le_lem_6621 hG s (by norm_num))
    have hγ : Fintype.card (Fin (G^[20] s + 2) → ι) ≤ G^[22] s := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact aux_le_lem_5100 hG s (L' (hι.trans hs0) (by norm_num)) hn2
    have h_step_7855 : aux_sym_883 ≤ G^[43] s :=
      aux_le_lem_9459 hG s (L' hA1 (by norm_num))
        (aux_le_lem_9459 hG s (aux_le_lem_9459 hG s (L' le_rfl (by norm_num)) le_rfl) (L' hγ (by norm_num)))
    have hβ : Fintype.card ι ^ G^[20] s ≤ G^[21] s := aux_le_lem_5100 hG s (L' (hι.trans hs0) (by norm_num)) le_rfl
    have hr' : r ≤ G^[21] s := by omega
    have h_step_27268 : aux_sym_10943 ≤ G^[46] s :=
      aux_le_lem_9459 hG s (aux_le_lem_5201 hG s (L' hr' (by norm_num))
        (aux_le_lem_9459 hG s h_step_7855 (L' hr' (by norm_num)))) (L' hs0 (by norm_num))
    have h_step_35040 : G aux_sym_10943 ≤ G^[47] s := by
      rw [Function.iterate_succ_apply']
      exact hG.1 h_step_27268
    have h_step_31999 : G s ≤ G^[47] s := L' (by rw [Function.iterate_one]) (by norm_num)
    have hMI : Fintype.card h_step_774 ≤ G^[44] s := by
      simp only [h_step_774, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      have h_step_48294 : Fintype.card ν ^ g ≤ G^[1] s := aux_le_lem_5100 hG s (hν.trans hs0) (hgs.trans hs0)
      have h_step_54951 : g * L ≤ G^[41] s := aux_le_lem_5201 hG s (L' (hgs.trans hs0) (by norm_num)) h_step_3799
      have hcol : Fintype.card ν ^ g * (g * L) ≤ G^[42] s := aux_le_lem_5201 hG s (L' h_step_48294 (by norm_num)) h_step_54951
      exact aux_le_lem_5201 hG s (aux_le_lem_5100 hG s (L' hβ (by norm_num)) (L' hr' (by norm_num)))
        (aux_le_lem_5100 hG s hcol (L' hr' (by norm_num)))
    exact aux_le_lem_9459 hG s (aux_le_lem_9459 hG s (aux_le_lem_9459 hG s (aux_le_lem_9459 hG s h_step_35040 h_step_31999)
      (L' hMI (by norm_num))) (L' hs0 (by norm_num)))
      (L' (i := 1) (one_le_two.trans (aux_le_lem_6621 hG s le_rfl)) (by norm_num))
  refine ⟨aux_sym_8494, h_step_30082, Nat.dvd_factorial h_step_30082 (h_step_36730.trans ?_), fun A _ x hx => ?_⟩
  · calc G g' ≤ G (G^[51] s) := hG.1 h_step_21305
      _ = G^[52] s := (Function.iterate_succ_apply' G 51 s).symm
      _ ≤ G^[60] s := aux_le_lem_5421 hG s (by norm_num)
  by_contra aux_sym_3246
  have aux_sym_6647 : ∀ p : h_step_774, x (minor p) = 0 := fun p => by
    by_contra hp
    exact aux_sym_3246 ⟨p.1, lin_indep_of_matrix_det_lem_4 x val p.1 p.2 hp⟩
  let h_step_52112 : aux_decl_45 K (D i) := (N : aux_decl_45 K (D i)) *
    ⟨(algebraMap R K (D i))⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let h_step_45774 : Option Λ → aux_decl_45 K (D i) := fun o => o.elim h_step_52112 fun l' => algebraMap R (aux_decl_45 K (D i)) (w l')
  have hwB : (fun o => algebraMap (aux_decl_45 K (D i)) K (h_step_45774 o)) = algHomOptionDef_5 (K := K) w (aeval w (H i)) := by
    funext o
    cases o with
    | none =>
      change (N : K) * (algebraMap R K (D i))⁻¹ = (algebraMap R K (aeval w (H i)))⁻¹
      rw [h_step_41128]
      field_simp
    | some l' => rfl
  have h_step_2947 : (aux_sym_8494 : aux_decl_45 K (D i)) = ∑ p : h_step_774, aeval h_step_45774 (a p) *
      (algebraMap R (aux_decl_45 K (D i)) (aeval w aux_sym_3334) ^ (G^[30] s * r) * minor p) := by
    apply FaithfulSMul.algebraMap_injective (aux_decl_45 K (D i)) K
    have := h_step_39738 ()
    rw [mul_one] at this
    rw [map_natCast, map_sum, this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, aeval_of_mvpoly_lem_11, hwB, h_step_6579 p]
    rfl
  apply hx
  rw [← map_natCast x, h_step_2947, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_mul, map_mul, aux_sym_6647 p, mul_zero, mul_zero]

end aux_sym_5167.aux_sym_6953.AuxNs5683
