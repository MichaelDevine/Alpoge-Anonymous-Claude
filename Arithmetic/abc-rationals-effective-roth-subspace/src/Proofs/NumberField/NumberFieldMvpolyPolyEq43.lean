import Proofs.NumberField.NumberFieldMvpolyPoly114
import Proofs.MvPolynomial.MvpolyPolyMatrix146

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.aux_sym_2892
open aux_sym_5167 MvPolynomial NumberField _root_.aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896
open Fintype (card)

namespace AuxNs4309

section Point
variable {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F)

theorem aux_sym_12 (y : z.A) : z.val y = z.φ y := by
  simp [aux_sym_5167.V.AuxStruct13.val]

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
    z.A.subtype.comp (aux_sym_6692 z hF c u hu) = aux_sym_416 (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [aux_sym_6692, aux_sym_416]
  · rintro (k | i) <;> simp [aux_sym_6692, aux_sym_416]

theorem aux_eq_lem_2425 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (aux_sym_6692 z hF c u hu) = aux_sym_416 c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [aux_sym_6692, aux_sym_416]
  · rintro (k | i)
    · simp only [aux_sym_6692, RingHom.comp_apply, aux_sym_416, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← aux_sym_12]
      exact (hF _).2
    · simp only [aux_sym_6692, RingHom.comp_apply, aux_sym_416, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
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
      RingHom.coe_coe, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← aux_sym_12]
    exact (hF f).2
  · intro i
    simp only [aux_sym_10400, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_X, Function.comp_apply]
    rw [← aux_sym_12]

theorem alg_hom_of_mvpoly_lem_9 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aux_sym_416 (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (aux_sym_416 (algebraMap F K ∘ c) u
        P) =
        aux_sym_416 c (z.val ∘ u) P := by
  have e1 : aux_sym_416 (algebraMap F K ∘ c) u P = (aux_sym_6692 z hF c u hu P : K) :=
    (RingHom.congr_fun (alg_hom_eq_lem_195 z hF c u hu) P).symm
  refine ⟨e1 ▸ (aux_sym_6692 z hF c u hu P).2, ?_⟩
  rw [e1, aux_sym_12, ← RingHom.comp_apply, aux_eq_lem_2425 z hF c u hu]

theorem alg_hom_eq_of_mvpoly_poly_lem_4 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    mvpolyPolyEvalDef_8 (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (mvpolyPolyEvalDef_8 (algebraMap F K ∘ c) u Θ q) = mvpolyPolyEvalDef_8 c (z.val ∘ u)
          (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (aux_sym_6692 z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (aux_sym_416 (algebraMap F K ∘ c) u)
      Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← alg_hom_eq_lem_195 z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (aux_sym_416 c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← aux_eq_lem_2425 z hF c u hu]
    · simp [ψ, aux_sym_12 z ⟨Θ, hΘ⟩]
  have e1 : mvpolyPolyEvalDef_8 (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1
      q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, aux_sym_12, ← RingHom.comp_apply, h2]
  rfl

theorem aeval_eval_of_mvpoly_lem_10 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val
          y) := by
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
    aux_sym_416 c x P = aeval (Sum.elim c x) P := by
  rw [aux_sym_416, aeval_def, algebraMap_int_eq]
  rfl

theorem eq_of_mvpoly_lem_162 {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : aux_sym_416 c x (rename (Sum.map j id) P) = aux_sym_416 (c
        ∘ j) x P := by
  rw [aeval_eq_of_mvpoly_lem_60, aeval_eq_of_mvpoly_lem_60, aeval_rename, Sum.elim_comp_map]
  rfl

theorem aux_sym_2151 {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (AuxNs3157.AuxNs47.subst c P) = aux_sym_416 (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [AuxNs3157.AuxNs47.subst, aux_sym_416]
  | add p q hp hq => simp only [AuxNs3157.AuxNs47.subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [AuxNs3157.AuxNs47.subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [aux_sym_416]

theorem aeval_eq_of_mvpoly_lem_191 (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (AuxNs3157.AuxNs47.subst c P) = aux_sym_416 c u P :=
  aux_sym_2151 c u P

theorem alg_hom_lem_166 {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    AuxNs3157.AuxNs47.subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K)
        (AuxNs3157.AuxNs47.subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [AuxNs3157.AuxNs47.subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [AuxNs3157.AuxNs47.subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [AuxNs3157.AuxNs47.subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem of_mvpoly_alg_hom_lem_6 {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : mvpolyFinsetAevalDef_14 T (fun i => AuxNs3157.AuxNs47.subst (algebraMap F K ∘ c) (ρ i)) x) :
        mvpolyFinsetAevalDef_14 T (fun i => AuxNs3157.AuxNs47.subst c (ρ i)) x := by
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
    aeval (fun o => o.elim y fun t => w (index e t)) (AuxNs3157.AuxNs47.subst c P) =
        (aux_decl_741 e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [AuxNs3157.AuxNs47.subst, aux_decl_741, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [AuxNs3157.AuxNs47.subst, map_add, Polynomial.map_add, Polynomial.eval₂_add,
        aux_decl_741] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [AuxNs3157.AuxNs47.subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul,
        aux_decl_741] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [aux_sym_2044, auxDef_2944, optionEquivLeft_X_some]
    · simp [aux_sym_2044, auxDef_2944, optionEquivLeft_X_none]
    · simp [aux_sym_2044, auxDef_2944, optionEquivLeft_X_some]

end h_step_2951

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem aux_lem_22205 {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : mvpolyDef_267 d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : mvpolyDef_267 d' r' t :=
  let ⟨H, h0, aux_sym_8921, hc, aux_sym_6589⟩ := h
  ⟨H, h0, aux_sym_8921.trans hd, fun α => (hc α).trans hr, aux_sym_6589⟩

theorem sum_of_mvpoly_alg_hom_lem (relation : numberFieldMvpolyAevalDef_5) (z : aux_sym_5167.V.AuxStruct13 K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : aux_sym_388 g P) (hP0 :
        AuxNs3157.AuxNs47.subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval
        (fun o => o.elim y fun t => x' t) (AuxNs3157.AuxNs47.subst c P) = 0) :
    mvpolyDef_267 g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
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
  have hq : aux_sym_8188.coeff k = AuxNs3157.AuxNs47.subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((AuxNs3157.AuxNs210.AuxNs3435.of_mvpoly_option_lem_19
      (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 hP _)).2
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
  ⟨hq.1.trans h, fun k => AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 h (hq.2 k)⟩

theorem of_mvpoly_ideal_lem_34 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : aux_sym_8528.AuxNs6735 γ s Φ
    Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (aux_sym_6589 : AuxNs91 g 𝓜 I) : AuxNs91 g' 𝓜 I :=
  ⟨aux_sym_6589.1, aux_sym_6589.2.1, aux_sym_6589.2.2.1.trans h, AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 h aux_sym_6589.2.2.2.1,
      of_mvpoly_poly_lem_7 h aux_sym_6589.2.2.2.2.1,
    fun f => of_mvpoly_poly_lem_7 h (aux_sym_6589.2.2.2.2.2.1 f), fun β =>
        AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 h (aux_sym_6589.2.2.2.2.2.2 β)⟩

theorem le_of_number_field_lem_62 [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem of_mvpoly_poly_lem_25 {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : aux_sym_388 N θ) (h_step_16731 : AuxNs4315 N el) (hdl : aux_sym_388 N dl) {v : F}
    (hD : aux_sym_416 c (x ∘ e) dl ≠ 0)
    (aux_sym_6589 : aux_sym_416 c (x ∘ e) dl * v = mvpolyPolyEvalDef_8 c (x ∘ e) (aux_sym_416 c x θ) el)
             :
    AuxNs6360 ((N + 1) ^ 2) (Sum.elim c x) v := by
  have h_step_55918 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = aux_sym_416 c (x ∘ e) P := by
    intro P
    rw [aeval_rename, aeval_eq_of_mvpoly_lem_60, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      aux_sym_416 c (x ∘ e) :=
    RingHom.ext fun P => by simpa using h_step_55918 P
  have aux_sym_8921 := h_step_16731.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 ?_ (AuxNs3157.AuxNs210.AuxNs3435.sum_of_mvpoly_lem_2
        _ _ fun i hi =>
      AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (?_ : N + i * N ≤ N + N * N)
          (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023
              (h_step_16731.2 i) _) (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_9332 hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
      (by nlinarith) (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 hdl _)
  · rw [h_step_55918]
    exact hD
  · rw [h_step_55918, aux_sym_6589]
    unfold mvpolyPolyEvalDef_8
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_eq_of_mvpoly_lem_60]

end Model

end AuxNs4309

end aux_sym_4781.aux_sym_9190.aux_sym_2892
