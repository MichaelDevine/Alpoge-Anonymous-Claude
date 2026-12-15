module
public import Proofs.WittSubspace.PolynomialRingsNs518WittSubspaceNs1066
public import Proofs.PolynomialRings.PolynomialRingsNs518MvpolyPolyEqPart3

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open MvPolynomial

namespace ArtinGaloisNs1320

variable {F : Type} [Field F] [CharZero F] {E : IntermediateField ℚ F}

private theorem mvpoly_poly_eventually_lem (p : MvPolynomial (Fin 2) E) (x : Fin 2 → E) :
    ((eval x p : E) : F) = eval (fun i => (x i : F)) (p.map (algebraMap E F)) := by
  change algebraMap E F (eval x p) = _
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  rfl

private theorem artin_galois_eq_lem_1472 (u w : Fin 2 → E) :
    abelianHeightsDef_2 (fun i => (u i : F)) (fun i => (w i : F)) = ((abelianHeightsDef_2 u w : E) : F) := by
  simp [abelianHeightsDef_2]

omit [CharZero F] in
private theorem polynomial_rings_ne_zero_lem_418 (a b : F) (u w : Fin 2 → F) :
    abelianHeightsDef_2 (a • u) (b • w) = a * b * abelianHeightsDef_2 u w := by
  simp only [abelianHeightsDef_2, Pi.smul_apply, smul_eq_mul]
  ring

private theorem artin_galois_eq_lem_3632 {δ : ℕ} {f : AbelianHeightsNs180 F δ} {h : AbelianHeightsNs180 E δ} {c : F}
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) (x : Fin 2 → E) :
    (fun i => (h.lift x i : F)) = c • f.lift (fun i => (x i : F)) := by
  funext e
  simp only [AbelianHeightsNs180.lift, Pi.smul_apply, smul_eq_mul]
  rw [mvpoly_poly_eventually_lem, hf e, eval_mul, eval_C]

private theorem abs_ne_zero_lem_206 {δ : ℕ} {f : AbelianHeightsNs180 F δ} {h : AbelianHeightsNs180 E δ} {c : F}
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) (hc : c ≠ 0) (x : Fin 2 → E) :
    ∀ n : ℕ, ∃ a : F, a ≠ 0 ∧
      (fun i => ((h.lift^[n] x) i : F)) = a • f.lift^[n] (fun i => (x i : F))
  | 0 => ⟨1, one_ne_zero, by simp⟩
  | n + 1 => by
    obtain ⟨a, ha, hx⟩ := abs_ne_zero_lem_206 hf hc x n
    refine ⟨c * a ^ δ, mul_ne_zero hc (pow_ne_zero _ ha), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', artin_galois_eq_lem_3632 hf, hx,
      polynomial_rings_eq_lem_6804 F δ f a, smul_smul]

private theorem artin_galois_iff_lem_22 (x : Fin 2 → E) : (fun i => (x i : F)) ≠ 0 ↔ x ≠ 0 := by
  refine not_congr ⟨fun h0 => funext fun i => ?_, fun h0 => ?_⟩
  · simpa using congrFun h0 i
  · funext i
    simp [h0]

end ArtinGaloisNs1320

theorem artin_galois_eq_lem_6796 : ArtinGaloisNs1320 := by
  intro F _ _ E δ f h c hc hf x
  unfold AbelianHeightsNs180.IsAbelianHeightsExistsPred148
  rw [ArtinGaloisNs1320.artin_galois_iff_lem_22]
  refine and_congr_right' (exists_congr fun i => exists_congr fun j => and_congr_right' ?_)
  obtain ⟨a, ha, hi⟩ := ArtinGaloisNs1320.abs_ne_zero_lem_206 hf hc x i
  obtain ⟨b, hb, hj⟩ := ArtinGaloisNs1320.abs_ne_zero_lem_206 hf hc x j
  have key := ArtinGaloisNs1320.polynomial_rings_ne_zero_lem_418 a b (f.lift^[i] fun k => (x k : F))
    (f.lift^[j] fun k => (x k : F))
  rw [← hi, ← hj, ArtinGaloisNs1320.artin_galois_eq_lem_1472] at key
  have hE : ((abelianHeightsDef_2 (h.lift^[i] x) (h.lift^[j] x) : E) : F) = 0 ↔
      abelianHeightsDef_2 (h.lift^[i] x) (h.lift^[j] x) = 0 := by simp
  rw [← hE, key]
  simp [ha, hb]

end Arithmetic2.PolynomialRingsNs518
