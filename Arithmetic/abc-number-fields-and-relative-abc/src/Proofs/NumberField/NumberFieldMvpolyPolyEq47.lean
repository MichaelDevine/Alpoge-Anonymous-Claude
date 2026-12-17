import Proofs.NumberField.NumberFieldMvpolyPolyLe66
import Proofs.MvPolynomial.MvpolyPolyMatrix156

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs272 aux_sym_5167.V.AuxNs6735
  aux_sym_5167.V.aux_sym_7037.AuxNs3435
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst intermediateFieldMvpolyAlgHomDef)
open aux_sym_5167.V.AuxNs1934 (AuxNs245)
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open Fintype (card)

namespace AuxNs4309

section Point
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

theorem aux_sym_12 (y : z.A) : z.val y = z.φ y := by
  simp [AuxStruct13.val]

theorem aux_sym_290 : z.val 0 = 0 := by
  simpa using aux_sym_12 z 0

theorem aux_lem_585 {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') =
    z.val y * z.val y' := by
  have h := aux_sym_12 z (⟨y, hy⟩ * ⟨y', hy'⟩)
  rw [map_mul, ← aux_sym_12, ← aux_sym_12] at h
  exact h

variable [Algebra F K] (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)

def aux_sym_6692 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    MvPolynomial (γ ⊕ σ) ℤ →+* z.A :=
  eval₂Hom (Int.castRingHom z.A) (Sum.elim (fun k => ⟨algebraMap F K (c k), (hF _).1⟩) fun i =>
      ⟨u i, hu i⟩)

def aux_sym_10400 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial σ F →+* z.A :=
  eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hF f).1) fun i => ⟨u i, hu i⟩

include hF

theorem alg_hom_eq_lem_195 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (aux_sym_6692 z hF c u hu) = aux_sym_636 (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [aux_sym_6692, aux_sym_636]
  · rintro (k | i) <;> simp [aux_sym_6692, aux_sym_636]

theorem aux_eq_lem_2425 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (aux_sym_6692 z hF c u hu) = aux_sym_636 c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [aux_sym_6692, aux_sym_636]
  · rintro (k | i)
    · simp only [aux_sym_6692, RingHom.comp_apply, aux_sym_636, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← aux_sym_12]
      exact (hF _).2
    · simp only [aux_sym_6692, RingHom.comp_apply, aux_sym_636, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
          Function.comp_apply]
      rw [← aux_sym_12]

theorem aeval_eq_lem_100 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (aux_sym_10400 z hF u hu) = (aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f; simp [aux_sym_10400]
  · intro i; simp [aux_sym_10400]

theorem aeval_eq_lem_88 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (aux_sym_10400 z hF u hu) = (aeval (z.val ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp only [aux_sym_10400, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← aux_sym_12]
    exact (hF f).2
  · intro i
    simp only [aux_sym_10400, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_X, Function.comp_apply]
    rw [← aux_sym_12]

theorem alg_hom_of_mvpoly_lem_9 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aux_sym_636 (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (aux_sym_636 (algebraMap F K ∘ c) u P) =
        aux_sym_636 c (z.val ∘ u) P := by
  have e1 : aux_sym_636 (algebraMap F K ∘ c) u P = (aux_sym_6692 z hF c u hu P : K) :=
    (RingHom.congr_fun (alg_hom_eq_lem_195 z hF c u hu) P).symm
  refine ⟨e1 ▸ (aux_sym_6692 z hF c u hu P).2, ?_⟩
  rw [e1, aux_sym_12, ← RingHom.comp_apply, aux_eq_lem_2425 z hF c u hu]

theorem alg_hom_eq_of_mvpoly_poly_lem_4 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) u Θ q) = mvpolyPolyEvalDef_14 c (z.val ∘ u) (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (aux_sym_6692 z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (aux_sym_636 (algebraMap F K ∘ c) u) Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← alg_hom_eq_lem_195 z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (aux_sym_636 c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← aux_eq_lem_2425 z hF c u hu]
    · simp [ψ, aux_sym_12 z ⟨Θ, hΘ⟩]
  have e1 : mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1 q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, aux_sym_12, ← RingHom.comp_apply, h2]
  rfl

theorem aeval_eval_of_mvpoly_lem_10 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val y) := by
  let ψ := Polynomial.eval₂RingHom (aux_sym_10400 z hF u hu) ⟨y, hy⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (aeval u).toRingHom y := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (aeval_eq_lem_100 z hF u hu) p
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (aeval (z.val ∘ u)).toRingHom (z.val y) := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (aeval_eq_lem_88 z hF u hu) p
    · simp [ψ, aux_sym_12 z ⟨y, hy⟩]
  have e1 : R.eval₂ (aeval u).toRingHom y = (ψ R : K) := (RingHom.congr_fun h1 R).symm
  refine ⟨e1 ▸ (ψ R).2, ?_⟩
  rw [e1, aux_sym_12, ← RingHom.comp_apply, h2]
  rfl

end Point

section h_step_23099
variable {γ σ F : Type} [Field F]

theorem aeval_eq_of_mvpoly_lem_60 {S : Type} [CommRing S] (c : γ → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aux_sym_636 c x P = aeval (Sum.elim c x) P := by
  rw [aux_sym_636, aeval_def, algebraMap_int_eq]
  rfl

theorem eq_of_mvpoly_lem_162 {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : aux_sym_636 c x (rename (Sum.map j id) P) = aux_sym_636 (c ∘ j) x P := by
  rw [aeval_eq_of_mvpoly_lem_60, aeval_eq_of_mvpoly_lem_60, aeval_rename, Sum.elim_comp_map]
  rfl

theorem aux_sym_2151 {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = aux_sym_636 (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [subst, aux_sym_636]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [aux_sym_636]

theorem aeval_eq_of_mvpoly_lem_191 (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = aux_sym_636 c u P :=
  aux_sym_2151 c u P

theorem alg_hom_lem_166 {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K) (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem of_mvpoly_alg_hom_lem_6 {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : mvpolyFinsetAevalDef_14 T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x) :
        mvpolyFinsetAevalDef_14 T (fun i => subst c (ρ i)) x := by
  simpa only [mvpolyFinsetAevalDef_14, alg_hom_lem_166, pderiv_map, MvPolynomial.aeval_map_algebraMap] using h

end h_step_23099

section h_step_2951
variable {γ ι F : Type} [Field F] {s : ℕ} (e : Fin s ↪ ι)

def index (t : Finset.univ.map e) : Fin s := (Finset.mem_map.1 t.2).choose

theorem eq_of_finset_lem_121 (t : Finset.univ.map e) : e (index e t) = t := (Finset.mem_map.1 t.2).choose_spec.2

def aux_sym_2044 : γ ⊕ Option (Finset.univ.map e) → Option (γ ⊕ Fin s) :=
  Sum.elim (fun k => some (.inl k)) fun o => o.elim none fun t => some (.inr (index e t))

def auxDef_2944 {σ : Type} (c : γ → F) : MvPolynomial (γ ⊕ σ) ℤ →+* MvPolynomial σ F :=
  (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom

def aux_decl_741 (c : γ → F) (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) :
    Polynomial (MvPolynomial (Fin s) F) :=
  (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (aux_sym_2044 e) P)).map (auxDef_2944 c)

theorem aeval_eval_of_mvpoly_lem_20 {L : Type} [CommRing L] [Algebra F L] (c : γ → F)
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (y : L) (w : Fin s → L) :
    aeval (fun o => o.elim y fun t => w (index e t)) (subst c P) =
        (aux_decl_741 e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, aux_decl_741, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [subst, map_add, Polynomial.map_add, Polynomial.eval₂_add, aux_decl_741] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, aux_decl_741] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [aux_sym_2044, auxDef_2944, optionEquivLeft_X_some]
    · simp [aux_sym_2044, auxDef_2944, optionEquivLeft_X_none]
    · simp [aux_sym_2044, auxDef_2944, optionEquivLeft_X_some]

end h_step_2951

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem aux_lem_22205 {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : mvpolyDef_257 d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : mvpolyDef_257 d' r' t :=
  let ⟨H, h0, aux_sym_8921, hc, aux_sym_6589⟩ := h
  ⟨H, h0, aux_sym_8921.trans hd, fun α => (hc α).trans hr, aux_sym_6589⟩

theorem sum_of_mvpoly_alg_hom_lem (relation : numberFieldMvpolyAevalDef_5) (z : AuxStruct13 K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : aux_sym_388 g P) (hP0 : subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval (fun o => o.elim y fun t => x' t) (subst c P) = 0) :
    mvpolyDef_257 g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
  classical
  set aux_sym_8188 := aux_decl_741 e c P with hPf
  have hw : (fun o : Option (Finset.univ.map e) => o.elim y fun t => (x' ∘ e) (index e t)) =
      fun o => o.elim y fun t => x' t := by
    funext o
    cases o with
    | none => rfl
    | some t => simp [eq_of_finset_lem_121]
  have hgen : aux_sym_8188.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hPf, ← aeval_eval_of_mvpoly_lem_20, hw]
    exact hrel
  have aux_sym_8036 : aux_sym_8188 ≠ 0 := by
    intro h0
    apply hP0
    have h1 := aeval_eval_of_mvpoly_lem_20 e c P (L := MvPolynomial (Option (Finset.univ.map e)) F)
        (X none)
      (fun i => X (some ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩))
    have hX : (fun o : Option (Finset.univ.map e) => o.elim (X none) fun t =>
        (X (some ⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩) :
          MvPolynomial (Option (Finset.univ.map e)) F)) = X := by
      funext o
      cases o with
      | none => rfl
      | some t =>
        have ht : (⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩ :
            Finset.univ.map e) = t :=
          Subtype.ext (eq_of_finset_lem_121 e t)
        simp only [Option.elim_some, ht]
    rw [hX, aeval_X_left_apply] at h1
    rw [h1, ← hPf, h0, Polynomial.eval₂_zero]
  set k := aux_sym_8188.natTrailingDegree with hk
  obtain ⟨R, hR⟩ : Polynomial.X ^ k ∣ aux_sym_8188 :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have aux_sym_6142 : aux_sym_8188.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr aux_sym_8036
  have h_step_12408 : R.coeff 0 = aux_sym_8188.coeff k := by
    have h := Polynomial.coeff_X_pow_mul R k 0
    rw [zero_add] at h
    rw [hR, h]
  have h_step_42389 : R.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hgen
    exact (mul_eq_zero.mp hgen).resolve_left (pow_ne_zero _ hy0)
  obtain ⟨-, aux_sym_1515⟩ := aeval_eval_of_mvpoly_lem_10 z hF (x' ∘ e) (fun i => (hx _).1) hy R
  have hxe : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  rw [h_step_42389, aux_sym_290, hxe, hyv, Polynomial.eval₂_at_zero, h_step_12408] at aux_sym_1515
  set q := (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (aux_sym_2044 e) P)).coeff k
  have hq : aux_sym_8188.coeff k = subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((of_mvpoly_option_lem_19 (aux_sym_10023 hP _)).2
      k) ?_ ?_
  · rw [← hq]
    exact aux_sym_6142
  · rw [← hq]
    simpa using aux_sym_1515.symm

end Relation

section Bounds
variable {a : ℕ} {G : ℕ → ℕ}

theorem aux_le_lem_2815 (hG : AuxNs6762 a G) (b : ℕ) : (a + b + 2) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold aux_sym_6031
  exact Nat.pow_le_pow_right (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem aux_le_lem_22 (hG : AuxNs6762 a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by norm_num) _) (aux_le_lem_2815 hG b)

theorem aux_sym_582 (hG : AuxNs6762 a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((aux_le_lem_22 hG _).trans' (by omega))

theorem aux_le_lem_5421 (hG : AuxNs6762 a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  refine (Monotone.iterate hG.1 i hb).trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact Monotone.iterate hG.1 i (aux_sym_582 hG d b')

theorem aux_le_lem_5876 (hG : AuxNs6762 a G) {A B M : ℕ} (hA : A ≤ M + 1) (hB : B ≤ M) : A * (1 + B * B) ≤
    G M := by
  refine le_trans ?_ (aux_le_lem_2815 hG M)
  have h1 : A * (1 + B * B) ≤ (M + 1) * (1 + M * M) := Nat.mul_le_mul hA (by nlinarith)
  refine h1.trans (le_trans ?_ (Nat.pow_le_pow_left (by omega : M + 2 ≤ a + M + 2) 3))
  ring_nf
  nlinarith

theorem aux_le_lem_8549 {A B M : ℕ} {S C Y : ℝ} (hS : 0 ≤ S) (hY : 0 ≤ Y) (hC : C ≤ B * (B * (1 + S)))
    (hM : A * (1 + B * B) ≤ M) : A * (1 + C + Y) ≤ M * (1 + S + Y) := by
  have hM' : (A : ℝ) * (1 + B * B) ≤ M := by exact_mod_cast hM
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h0 : 0 ≤ (A : ℝ) * (S + B * B * Y) := by positivity
  calc (A : ℝ) * (1 + C + Y) ≤ A * (1 + B * (B * (1 + S)) + Y) := by gcongr
    _ ≤ A * (1 + B * B) * (1 + S + Y) := by nlinarith
    _ ≤ M * (1 + S + Y) := mul_le_mul_of_nonneg_right hM' (by positivity)

end Bounds

section Model
variable {F : Type} [Field F]

theorem of_mvpoly_poly_lem_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : AuxNs4315 g q) : AuxNs4315 g' q :=
  ⟨hq.1.trans h, fun k => aux_sym_6714 h (hq.2 k)⟩

theorem of_mvpoly_ideal_lem_34 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : AuxNs400 γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (aux_sym_6589 : AuxNs91 g 𝓜 I) : AuxNs91 g' 𝓜 I :=
  ⟨aux_sym_6589.1, aux_sym_6589.2.1, aux_sym_6589.2.2.1.trans h, aux_sym_6714 h aux_sym_6589.2.2.2.1, of_mvpoly_poly_lem_7 h aux_sym_6589.2.2.2.2.1,
    fun f => of_mvpoly_poly_lem_7 h (aux_sym_6589.2.2.2.2.2.1 f), fun β => aux_sym_6714 h (aux_sym_6589.2.2.2.2.2.2 β)⟩

theorem le_of_number_field_lem_62 [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem of_mvpoly_poly_lem_25 {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : aux_sym_388 N θ) (h_step_16731 : AuxNs4315 N el) (hdl : aux_sym_388 N dl) {v : F}
    (hD : aux_sym_636 c (x ∘ e) dl ≠ 0)
    (aux_sym_6589 : aux_sym_636 c (x ∘ e) dl * v = mvpolyPolyEvalDef_14 c (x ∘ e) (aux_sym_636 c x θ) el) :
    AuxNs6360 ((N + 1) ^ 2) (Sum.elim c x) v := by
  have h_step_55918 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = aux_sym_636 c (x ∘ e) P := by
    intro P
    rw [aeval_rename, aeval_eq_of_mvpoly_lem_60, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      aux_sym_636 c (x ∘ e) :=
    RingHom.ext fun P => by simpa using h_step_55918 P
  have aux_sym_8921 := h_step_16731.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine aux_sym_6714 ?_ (sum_of_mvpoly_lem_2 _ _ fun i hi =>
      aux_sym_6714 (?_ : N + i * N ≤ N + N * N)
          (aux_lem_8754 (aux_sym_10023 (h_step_16731.2 i) _) (aux_lem_9332 hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact aux_sym_6714 (by nlinarith) (aux_sym_10023 hdl _)
  · rw [h_step_55918]
    exact hD
  · rw [h_step_55918, aux_sym_6589]
    unfold mvpolyPolyEvalDef_14
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_eq_of_mvpoly_lem_60]

end Model

end AuxNs4309

end aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892

namespace aux_sym_5167.V.AuxNs391
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs272 aux_sym_5167.V.AuxNs6735
  aux_sym_5167.V.aux_sym_7037.AuxNs3435 aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892 aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892.AuxNs4309
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst intermediateFieldMvpolyAlgHomDef)
open Fintype (card)

theorem aux_lem_9824 (aux_sym_7162 : numberFieldMvpolyAlgHomDef_13) (relation : numberFieldMvpolyAevalDef_5)
    (model : auxDef_3703) :
    auxDef_6690 := by
  intro hlift h_step_31574 hcover a G G' aux_sym_5024 hquot h_step_26414 hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι h_step_39677 hρ
    het hx0 hnd
  obtain ⟨h_step_19720, h_step_256⟩ := aux_sym_5024
  obtain ⟨K, _, _, x', z, hloc, hF, hx, h_step_47661, hind⟩ := aux_sym_7162 hlift F γ ι s c e ρ x het
  have h_step_41993 := of_mvpoly_alg_hom_lem_6 _ c ρ x' h_step_47661
  obtain ⟨γ', _, c', j, θ, W, B, A, h_step_2949, hθ, hW, hB, hA, h_step_16576, h_step_12352⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ h_step_41993 hind
  dsimp only at h_step_12352
  obtain ⟨h_step_4185, aux_sym_2099, h_step_14137, hBA⟩ := h_step_12352
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have h_step_50645 : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, aux_sym_636 (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (aux_sym_636 (algebraMap F K ∘ c) x' P) = aux_sym_636 c x P := by
    intro P
    have h := alg_hom_of_mvpoly_lem_9 z hF c x' hxA P
    rwa [hvx] at h
  have h_step_55918 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      aux_sym_636 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          aux_sym_636 (algebraMap F K ∘ c) x' P := by
    intro P
    rw [eq_of_mvpoly_lem_162, Function.comp_assoc, h_step_2949.1]
  have aux_sym_8036 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, aux_sym_636 c x P ≠ 0 →
      aux_sym_636 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [h_step_55918] at h0
    apply hP
    rw [← (hspec P).2, h0, aux_sym_290]
  have h_step_13186 : ∀ l, x' l ≠ 0 := fun l h0 => hx0 l (by rw [← (hx l).2, h0, aux_sym_290])
  set g₁ := G g + a + g with hg₁
  have h_step_2695 := aux_le_lem_22 h_step_19720 g
  have h_step_31993 : g₁ ≤ G^[2] g := by
    have h := aux_le_lem_2815 h_step_19720 (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := h_step_2949.2.1
    omega
  obtain ⟨Φ, _, 𝓜, aux_sym_9042, co, sym, h_step_46584, -, aux_sym_2202, h_step_27731, huniv⟩ :=
      model h_step_31574 hcover a G h_step_19720 hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (aux_sym_6714 (by omega) hθ) (of_mvpoly_poly_lem_7 (by omega) hW) (of_mvpoly_poly_lem_7 (by omega) hB)
    (fun l => of_mvpoly_poly_lem_7 (by omega) (hA l)) h_step_16576 hind h_step_13186
    (fun f => ⟨aux_sym_6714 (by omega) (aux_sym_10023 (hnd f).1 _),
      aux_sym_6714 (by omega) (aux_sym_10023 (hnd f).2.1 _), aux_sym_8036 _ (hnd f).2.2.1,
          aux_sym_8036 _ (hnd f).2.2.2⟩)
    h_step_4185 aux_sym_2099 h_step_14137 hBA
  set N := G^[4] g₁ with hN
  have h_step_32709 : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact aux_le_lem_5421 h_step_19720 le_rfl h_step_31993
  have aux_sym_6565 : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (aux_le_lem_5421 h_step_19720 hi le_rfl).trans (h_step_256 g)
  have h_step_27925 : G g ≤ N := by
    have h := aux_le_lem_5421 h_step_19720 (i := 1) (j := 4) (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have aux_sym_7004 : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact aux_sym_6565 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => le_of_number_field_lem_62 (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => h_step_2949.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_2949.2.1) (by positivity)
  by_cases h_step_44293 : aux_sym_636 c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply aux_sym_2202.1.ne_zero
      rw [← aux_sym_2151, h0, map_zero]
    have h_step_17180 : aeval (x ∘ e) (subst c' 𝓜.dl) = 0 := by
      rw [aeval_eq_of_mvpoly_lem_191]
      exact h_step_44293
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) h_step_46584.2.2.2.1 hsub h_step_17180
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (aux_le_lem_5876 h_step_19720 (by omega) (h_step_27925.trans h_step_32709)).trans aux_sym_7004
    refine aux_lem_22205 hrel (h_step_32709.trans (aux_sym_6565 6 (by omega))) ?_
    have := aux_le_lem_8549 (Y := 0) hS le_rfl hC hM
    simpa using this
  have h_step_9810 : G g ≤ G' g := by
    have h := aux_sym_6565 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases h_step_6542 : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, aux_sym_388 g h ∧ aux_sym_636 c x h = 0 ∧
      aux_sym_636 (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, aux_sym_8602, hh'⟩ := h_step_6542
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, h_step_34635⟩ := h_step_26414 g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh h_step_41993
    rw [aux_sym_2151 c x' h] at h_step_34635
    have hrel := sum_of_mvpoly_alg_hom_lem relation z hF e c P hP hP0 x' x hx (hspec h).1 hh'
      (by rw [(hspec h).2, aux_sym_8602]) h_step_34635
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := aux_le_lem_22 h_step_19720 (G g); omega)
      (aux_sym_6565 2 (by omega))
    refine aux_lem_22205 hrel h_step_9810 (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at h_step_6542
    obtain ⟨h_step_54662, h_step_41106⟩ := alg_hom_of_mvpoly_lem_9 z hF c' (x' ∘ e) (fun i => hxA _) 𝓜.dl
    rw [h_step_50645] at h_step_41106
    obtain ⟨h_step_14226, h_step_10599⟩ := alg_hom_of_mvpoly_lem_9 z hF c' x' hxA θ
    rw [hvx] at h_step_10599
    have h_step_9735 : ∀ f, aux_sym_9042 f ∈ z.A ∧
        aux_sym_636 c' (x ∘ e) 𝓜.dl * z.val (aux_sym_9042 f) = mvpolyPolyEvalDef_14 c' (x ∘ e) (aux_sym_636 c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨h_step_31513, h_step_34158⟩ := alg_hom_eq_of_mvpoly_poly_lem_4 z hF c' (x' ∘ e) (fun i => hxA _) h_step_14226 (𝓜.el f)
      rw [h_step_50645, h_step_10599] at h_step_34158
      have hinv : (aux_sym_636 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ h_step_54662 (by rw [h_step_41106]; exact h_step_44293)
      have hmem : aux_sym_9042 f ∈ z.A := by
        have h := aux_sym_2202.2.2 f
        have hq : aux_sym_9042 f = (aux_sym_636 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            mvpolyPolyEvalDef_14 (algebraMap F K ∘ c') (x' ∘ e) (aux_sym_636 (algebraMap F K ∘ c') x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ aux_sym_2202.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv h_step_31513
      refine ⟨hmem, ?_⟩
      rw [← h_step_41106, ← aux_lem_585 z h_step_54662 hmem, aux_sym_2202.2.2 f, h_step_34158]
    have hWx : mvpolyPolyEvalDef_14 c' (x ∘ e) (aux_sym_636 c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, h_step_29859⟩ := alg_hom_eq_of_mvpoly_poly_lem_4 z hF c' (x' ∘ e) (fun i => hxA _) h_step_14226 𝓜.W
      rw [h_step_50645, h_step_10599, aux_sym_2202.2.1, aux_sym_290] at h_step_29859
      exact h_step_29859.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, aux_sym_636 c' x θ, fun f => z.val (aux_sym_9042 f),
        co, sym,
      ⟨h_step_2949.1, h_step_2949.2.1.trans h_step_9810, fun k => (h_step_2949.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_9810) (by positivity))⟩,
      of_mvpoly_ideal_lem_34 (h_step_32709.trans (aux_sym_6565 6 (by omega))) h_step_46584,
          ⟨isUnit_iff_ne_zero.mpr h_step_44293, hWx, fun f => (h_step_9735 f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show aux_sym_9042 (co l) = x' l from congrFun h_step_27731 l, (hx l).2]
    · intro f
      have hq := of_mvpoly_poly_lem_25 c' x e θ (𝓜.el f) 𝓜.dl (aux_sym_6714 h_step_27925 hθ)
          (h_step_46584.2.2.2.2.2.1 f)
        h_step_46584.2.2.2.1 h_step_44293 (h_step_9735 f).2
      have h_step_43670 := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at h_step_43670
      simp only [Sum.elim_inl, Sum.elim_inr] at h_step_43670
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (aux_le_lem_2815 h_step_19720 N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := aux_le_lem_5421 h_step_19720 (i := 2) (j := 2) le_rfl h_step_32709
        rw [← Function.iterate_add_apply] at h
        exact le_trans (h_step_19720.1 hsq) h
      have aux_sym_1374 : G g ≤ G^[8] g := by
        have h := aux_le_lem_5421 h_step_19720 (i := 1) (j := 8) (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have aux_sym_8491 : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact h_step_256 g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (aux_le_lem_5876 h_step_19720 (by omega) aux_sym_1374).trans aux_sym_8491
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun l _ => le_of_number_field_lem_62 _
      rw [← add_assoc] at h_step_43670
      exact h_step_43670.trans (aux_le_lem_8549 hS hX hC hM)
    · intro S _ c'' T Θ v' h_step_32556 h_step_32494
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' h_step_32556 h_step_32494
      refine ⟨h1, fun f => ?_, fun h hh aux_sym_8602 => ?_⟩
      · simpa only [eq_of_mvpoly_lem_162] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [h_step_55918]; exact h_step_6542 h hh aux_sym_8602)
        rwa [eq_of_mvpoly_lem_162] at h4

end aux_sym_5167.V.AuxNs391
