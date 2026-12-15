import Proofs.SchemesCurves.SchemeSettingArtinGaloisNs206
import Proofs.SchemesCurves.MatrixLinearNs1780SchemesCurvesEq

namespace Arithmetic2.Parshin.SchemeSetting
open MvPolynomial
namespace MatrixLinearNs1780

variable {A : Type} [CommRing A]

theorem split (p : MvPolynomial (Fin 2) A) : ∃ h k, p = C (constantCoeff p) + X 0 * h + X 1 * k := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨h, k, e⟩ := hp
    obtain ⟨h', k', e'⟩ := hq
    exact ⟨h + h', k + k', by rw [map_add, map_add]; linear_combination e + e'⟩
  | mul_X p i _ =>
    fin_cases i
    · exact ⟨p, 0, by simp [mul_comm]⟩
    · exact ⟨0, p, by simp [mul_comm]⟩

noncomputable abbrev idealDef_14 (b : A) (j : Fin 2) : NodeRing b := Ideal.Quotient.mk _ (X j)

theorem ideal_exists_lem_52 (b : A) : idealDef_14 b 0 * idealDef_14 b 1 = algebraMap A _ b := by
  rw [← map_mul]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)

theorem polynomialRingsDef_800 [IsDomain A] {b : A} (hb : b ≠ 0) (s t : NodeRing b) (h : idealDef_14 b 1 * s + idealDef_14 b 0 * t = 0) :
    ∃ c, s = c * idealDef_14 b 0 ∧ t = -c * idealDef_14 b 1 := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [← map_mul, ← map_mul, ← map_add, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
  obtain ⟨p, hp⟩ := h
  have h0 : constantCoeff p = 0 := by simpa [hb] using congr(constantCoeff $hp)
  obtain ⟨h, k, e⟩ := split p
  rw [h0, map_zero, zero_add] at e
  subst e
  have h1 : X 0 ∣ X 1 * (s + C b * k) :=
    ⟨-t - C b * h + X 1 * (X 0 * h + X 1 * k), by linear_combination -hp⟩
  obtain ⟨c, hc⟩ := (X_dvd_mul_iff.mp h1).resolve_left (by rw [X_dvd_X]; decide)
  have h2 : t + C b * h = X 1 * (X 0 * h + X 1 * k - c) :=
    mul_left_cancel₀ (X_ne_zero 0) (by linear_combination -hp - X 1 * hc)
  refine ⟨Ideal.Quotient.mk _ (c - X 1 * k), ?_, ?_⟩
  · rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton']
    exact ⟨k, by linear_combination -hc⟩
  · rw [← map_neg, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton']
    exact ⟨h, by linear_combination -h2⟩

theorem matrix_linear_exists_lem_252 [IsDomain A] {b : A} (hb : b ≠ 0) {T : Type} [CommRing T] [Algebra (NodeRing b) T]
    [Module.Flat (NodeRing b) T] (s t : T) (h : idealDef_14 b 1 • s + idealDef_14 b 0 • t = 0) :
    ∃ c, s = idealDef_14 b 0 • c ∧ t = -(idealDef_14 b 1 • c) := by
  obtain ⟨k, a, y, h1, h2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := NodeRing b) (M := T)
    (f := ![idealDef_14 b 1, idealDef_14 b 0]) (x := ![s, t]) (by simpa using h)
  choose c hc hc' using fun j => polynomialRingsDef_800 hb (a 0 j) (a 1 j) (by simpa using h2 j)
  refine ⟨∑ j, c j • y j, (h1 0).trans ?_, (h1 1).trans ?_⟩
  · simp only [Finset.smul_sum, hc, smul_smul, mul_comm]
  · simp only [Finset.smul_sum, hc', smul_smul, ← Finset.sum_neg_distrib, neg_mul, neg_smul, mul_comm (c _)]

theorem core_arithmetic_exists_of_card_lem_6 {b : A} {T : Type} [CommRing T] [Algebra (NodeRing b) T] [Algebra A T] [IsScalarTower A (NodeRing b) T]
    (D : Derivation A T T) (I : Ideal T) (h : ∀ j, D (algebraMap _ T (idealDef_14 b j)) ∈ I) (s : NodeRing b) :
    D (algebraMap _ T s) ∈ I := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  induction s using MvPolynomial.induction_on with
  | C a =>
    have : algebraMap (NodeRing b) T (Ideal.Quotient.mk _ (C a)) = algebraMap A T a :=
      (IsScalarTower.algebraMap_apply A (NodeRing b) T a).symm
    rw [this, D.map_algebraMap]; exact I.zero_mem
  | add p q hp hq => rw [map_add, map_add, D.map_add]; exact I.add_mem hp hq
  | mul_X p i hp => rw [map_mul, map_mul, D.leibniz]; exact I.add_mem (I.smul_mem _ (h i)) (I.smul_mem _ hp)

theorem tangent_2 {b : A} {k : Type} [CommRing k] [Algebra (NodeRing b) k] [Algebra A k] [IsScalarTower A (NodeRing b) k]
    (h : ∀ j, algebraMap _ k (idealDef_14 b j) = 0) : ∃ D : Derivation A (NodeRing b) k, D (idealDef_14 b 0) = 1 := by
  let : Algebra (MvPolynomial (Fin 2) A) k := ((algebraMap (NodeRing b) k).comp (Ideal.Quotient.mk _)).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin 2) A) (NodeRing b) k := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A (MvPolynomial (Fin 2) A) k :=
    .of_algebraMap_eq fun a => IsScalarTower.algebraMap_apply A (NodeRing b) k a
  have h' : ∀ j, algebraMap (MvPolynomial (Fin 2) A) k (X j) = 0 := h
  obtain ⟨D, hD⟩ := schemes_curves_eq_of_surj_lem_8 (T := NodeRing b) Ideal.Quotient.mk_surjective (mkDerivation A fun _ => (1 : k))
    fun s hs => (schemes_curves_eq_zero_of_ideal_lem_4 _ _ (by
      rintro _ rfl
      refine ⟨by simp [Algebra.smul_def, h'], fun m => ?_⟩
      rw [← algebraMap_smul (NodeRing b), Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_smul]) s
      (Ideal.Quotient.eq_zero_iff_mem.mp hs)).1
  exact ⟨D, (hD (X 0)).trans (mkDerivation_X _ _ _)⟩

end MatrixLinearNs1780
open MatrixLinearNs1780

theorem MatrixLinearNs1780 : IsSchemesCurvesEqPred116 := by
  rintro A A' B _ _ _ _ _ _ _ _ _ δ q hq hn b hb ⟨B', _, u, v, q', hu, core_arithmetic_eq_lem_15176, huv, hq', rfl, hxy⟩
  algebraize [u, v, u.comp (algebraMap A B)]
  have : IsScalarTower A (NodeRing b) B' := .of_algebraMap_eq' huv
  have : Algebra.FormallyUnramified A' (B ⧸ Ideal.span (.range δ)) := hn
  have : Algebra.FormallyUnramified A (B ⧸ Ideal.span (.range δ)) := .comp A A' _
  obtain ⟨d, hd⟩ := schemes_curves_eq_lem_2244 B' (δ.restrictScalars A)
  replace hd : ∀ s, d (u s) = u (δ s) := hd
  have hx : v (idealDef_14 b 0) * v (idealDef_14 b 1) = algebraMap A B' b := by
    rw [← map_mul, ideal_exists_lem_52]; exact congr($huv.symm b)
  obtain ⟨c, hc, hc'⟩ := matrix_linear_exists_lem_252 hb (d (v (idealDef_14 b 0))) (d (v (idealDef_14 b 1))) (by
    have := congr(d $hx)
    rw [d.leibniz, d.map_algebraMap, add_comm] at this
    exact this)
  replace hc : d (v (idealDef_14 b 0)) = v (idealDef_14 b 0) * c := hc
  replace hc' : d (v (idealDef_14 b 1)) = -(v (idealDef_14 b 1) * c) := hc'
  have key : ∀ I : Ideal B', (∀ j, v (idealDef_14 b j) * c ∈ I) → ∀ s, u (δ s) ∈ I := fun I hI s => by
    rw [← hd]
    refine artin_galois_mem_lem_154 (NodeRing b) d I (core_arithmetic_exists_of_card_lem_6 d I (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)) _
    · exact hc ▸ hI 0
    · exact hc' ▸ I.neg_mem (hI 1)
  have hδ := key q' fun j => q'.mul_mem_right _ (hxy j)
  have h_le_hyp_2628 : c ∉ q' := fun h_le_hyp_2628 => by
    obtain ⟨D, hD⟩ := tangent_2 (b := b) (k := B' ⧸ q') fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (hxy j)
    obtain ⟨D', hD'⟩ := schemes_curves_eq_lem_3938 B' D
    have z : ∀ a ∈ q', ∀ m : B' ⧸ q', a • m = 0 := fun a ha m => by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul]
    have h1 := schemes_curves_eq_zero_of_ideal_lem_4 D' (.range fun j => v (idealDef_14 b j) * c) (by
      rintro _ ⟨j, rfl⟩
      exact ⟨by rw [D'.leibniz, z _ h_le_hyp_2628, z _ (hxy j), add_zero], z _ (q'.mul_mem_left _ h_le_hyp_2628)⟩)
    have h2 := schemes_curves_eq_zero_of_ideal_lem_2 (.range δ) (D'.compAlgebraMap B) (by
      rintro _ ⟨s, rfl⟩
      exact h1 _ (key _ (fun j => Ideal.subset_span (Set.mem_range_self (f := fun j => v (idealDef_14 b j) * c) j)) s))
    have h3 := schemes_curves_eq_zero_of_separable_lem B D' fun s => congr($h2 s)
    rw [← hD', h3] at hD
    exact zero_ne_one hD
  refine ⟨hδ, fun a => ⟨fun ⟨s, hs, h⟩ => ?_, fun ⟨e, he, r, h⟩ => ?_⟩⟩
  · have hle : Ideal.span (.range δ) ≤ ((Ideal.span (.range (idealDef_14 b))).map v).comap u := by
      rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      exact key _ (fun j => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self j)))) s
    obtain ⟨t, ht, h'⟩ := schemes_curves_exists_of_ideal_lem_28 (Ideal.span (.range (idealDef_14 b))) q' (algebraMap A _ a) (u s) hs (by
      have := hle h
      rw [Ideal.mem_comap, map_mul] at this
      rwa [← IsScalarTower.algebraMap_apply])
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    refine ⟨constantCoeff t, fun hm => ht ?_, ?_⟩
    · obtain ⟨h, k, e⟩ := split t
      rw [e]
      simp only [map_add, map_mul]
      refine q'.add_mem (q'.add_mem ?_ (q'.mul_mem_right _ (hxy 0))) (q'.mul_mem_right _ (hxy 1))
      exact congr($huv (constantCoeff t)) ▸ hm
    · obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h'
      choose w' hw' using fun j => Ideal.Quotient.mk_surjective (w j)
      rw [Fin.sum_univ_two, ← hw', ← hw'] at hw
      have : Ideal.Quotient.mk (Ideal.span {X 0 * X 1 - C b}) (w' 0 * X 0 + w' 1 * X 1) = Ideal.Quotient.mk _ (t * C a) := hw
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at this
      obtain ⟨p, hp⟩ := this
      exact ⟨constantCoeff p, by simpa [mul_comm, eq_comm] using congr(constantCoeff $hp)⟩
  · refine schemes_curves_exists_of_ideal_lem_28 _ q' _ (c * algebraMap A B' e) (fun hm => (hq'.mem_or_mem hm).elim h_le_hyp_2628 he) ?_
    have : d (v (idealDef_14 b 0)) ∈ (Ideal.span (.range δ)).map u := artin_galois_mem_lem_154 B d _
      (fun s => by have := hd s ▸ Ideal.mem_map_of_mem u (Ideal.subset_span (Set.mem_range_self (f := δ) s)); exact this) _
    rw [← IsScalarTower.algebraMap_apply, mul_assoc, ← map_mul, h, map_mul, ← hx]
    convert Ideal.mul_mem_right (v (idealDef_14 b 1) * algebraMap A B' r) _ this using 1
    rw [hc]; ring

end Arithmetic2.Parshin.SchemeSetting
