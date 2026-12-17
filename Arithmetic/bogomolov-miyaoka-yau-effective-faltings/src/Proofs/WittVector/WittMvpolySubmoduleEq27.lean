import Proofs.NumberField.NumberFieldPlaceMvpolyMem5

noncomputable section
namespace aux_sym_5167.Flat
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10058

namespace AuxNs1159

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type}

theorem eval_eq_of_mvpoly_ring_hom_lem_3 {A B σ : Type} [CommRing A] [CommRing B] (k : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : k (eval₂ (Int.castRingHom A) g f) = eval₂ (Int.castRingHom B) (k ∘ g) f := by
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem coeff_lem_44 (l : ι) (j : ℕ) :
    (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) l).coeff j = if h : j < n then X ⟨(l, j), h⟩ else 0 := rfl

theorem coeff_eq_lem_105 {S : Type} [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (z : aux_sym_3628 p ι S) (v : aux_sym_384 fun _ : ι => n) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z (X v) = (z v.1.1).coeff v.1.2 := by
  simp [ev]

theorem coeff_aeval_eq_of_mvpoly_lem_5 (z : ι → AuxNs265 p) (f : MvPolynomial ι ℤ) {j : ℕ} (hj : j < n) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z ((symbol p n f).coeff j) = (aeval z f).coeff j := by
  have h1 : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z ((symbol p n f).coeff j) =
      (WittVector.map (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z).toRingHom (symbol p n f)).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  have key : ∀ w : AuxNs265 p, w.coeff j = (WittVector.truncate (p := p) n w).coeff ⟨j, hj⟩ := fun w =>
    (WittVector.coeff_truncate w ⟨j, hj⟩).symm
  rw [h1, key, key (aeval z f), symbol, eval_eq_of_mvpoly_ring_hom_lem_3, eval_eq_of_mvpoly_ring_hom_lem_3, aeval_def, algebraMap_int_eq,
    eval_eq_of_mvpoly_ring_hom_lem_3]
  congr 2
  funext l
  ext i
  simp only [Function.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, coeff_lem_44, dif_pos i.2]
  exact coeff_eq_lem_105 z ⟨(l, i), i.2⟩

theorem of_mvpoly_lem_132 (f : MvPolynomial ι ℤ) : aux_sym_9980 p n f =
    eval₂ (Int.castRingHom _) (fun l => (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) l).coeff 0 ^ p ^ (n - 1)) f := by
  rw [aux_sym_9980, aux_sym_2528, aeval_def, eval₂_map]
  congr 1

theorem coeff_aeval_eq_of_mvpoly_lem_20 (hn : 0 < n) (z : ι → AuxNs265 p) (f : MvPolynomial ι ℤ) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z (aux_sym_9980 p n f) = (aeval z f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (aux_sym_1256.aux_sym_7932 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p)).injective p
  have h1 : (aeval z f).coeff 0 ^ p ^ (n - 1) =
      iterateFrobenius (aux_sym_1256.aux_sym_7932 p) p (n - 1) (WittVector.constantCoeff (aeval z f)) := by
    rw [iterateFrobenius_def]
    rfl
  have h2 := eval_eq_of_mvpoly_ring_hom_lem_3 (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z).toRingHom
    (fun l => (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) l).coeff 0 ^ p ^ (n - 1)) f
  rw [h1, of_mvpoly_lem_132, aeval_def, algebraMap_int_eq, eval_eq_of_mvpoly_ring_hom_lem_3, eval_eq_of_mvpoly_ring_hom_lem_3]
  refine h2.trans ?_
  congr 1
  funext l
  change ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z ((aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) l).coeff 0 ^ p ^ (n - 1)) =
    iterateFrobenius (aux_sym_1256.aux_sym_7932 p) p (n - 1) ((z l).coeff 0)
  rw [map_pow, coeff_lem_44, dif_pos hn, iterateFrobenius_def]
  exact congrArg (· ^ p ^ (n - 1)) (coeff_eq_lem_105 z ⟨(l, 0), hn⟩)

theorem eq_zero_of_mvpoly_aeval_lem_12 {κ : Type} {k : ℕ} {ρ : κ → MvPolynomial ι ℤ} (z : ι → AuxNs265 p) (hz : ∀ i, aeval z (ρ i) = 0)
    {P : AuxNs1114 p n ι} (hP : P ∈ submoduleDef_112 p n k ρ) : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z P = 0 := by
  have hle : submoduleDef_112 p n k ρ ≤ LinearMap.ker (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z).toLinearMap := by
    rw [submoduleDef_112]
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    rw [aux_sym_8787, Submodule.mem_map] at ha
    obtain ⟨G, hG, rfl⟩ := ha
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul, AlgHom.toLinearMap_apply]
    have hcomp : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n)
        (fun i => symbol p n (ρ i)) G) = aeval (fun _ => (0 : aux_sym_1256.aux_sym_7932 p)) G := by
      rw [ev, ← AlgHom.comp_apply, ev, comp_aeval]
      congr 2
      funext v
      exact (coeff_aeval_eq_of_mvpoly_lem_5 (n := n) (j := v.1.2) z (ρ v.1.1) v.2).trans (by rw [hz, WittVector.zero_coeff])
    rw [hcomp, aeval_zero', Algebra.algebraMap_self, RingHom.id_apply]
    have h0 : constantCoeff G = 0 := by
      rw [constantCoeff_eq]
      by_contra h
      have hs := ((mem_restrictSupport_iff _).1 hG.1) (mem_support_iff.2 h)
      simp [aux_sym_377] at hs
      exact absurd hs (by norm_num)
    rw [h0, zero_mul]
  exact hle hP

theorem aux_eq_lem_2003 {Φ Ψ : Type} (z' : Ext ι Φ Ψ → AuxNs265 p) (P : AuxNs1114 p n ι) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ => n) z' (aux_sym_383 p n P) = ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (fun l => z' (.inl l)) P := by
  have h : (ev (aux_sym_1256.aux_sym_7932 p) (fun _ => n) z').comp
      (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) fun l => aux_sym_3790 p (fun _ : Ext ι Φ Ψ => n) (aux_sym_1256.aux_sym_7932 p) (.inl l)) =
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) fun l => z' (.inl l) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, coeff_eq_lem_105, coeff_lem_44, dif_pos v.2, coeff_eq_lem_105]
    exact coeff_eq_lem_105 z' _
  exact AlgHom.congr_fun h P

end AuxNs1159

theorem aux_lem_5422 : AuxNs1159 := by
  intro p _ n k ι κ ρ z hn
  exact ⟨fun f => AuxNs1159.coeff_aeval_eq_of_mvpoly_lem_20 hn z f, fun f j hj => AuxNs1159.coeff_aeval_eq_of_mvpoly_lem_5 z f hj,
    fun hz P hP => AuxNs1159.eq_zero_of_mvpoly_aeval_lem_12 z hz hP, fun Φ Ψ z' P => AuxNs1159.aux_eq_lem_2003 z' P⟩

end aux_sym_5167.Flat
