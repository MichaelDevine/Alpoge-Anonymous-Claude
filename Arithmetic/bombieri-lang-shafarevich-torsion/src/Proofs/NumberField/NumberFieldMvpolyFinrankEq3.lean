import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealEq
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq7
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq21
set_option autoImplicit false

namespace aux_sym_7646.B
open MvPolynomial NumberField aux_sym_4033 aux_sym_4033.aux_sym_5752

theorem AuxNs6908.up {N n c c' : ℕ} {H H' : ℝ} {K J : Type} [Field K] [NumberField K] {G : J → aux_sym_123 N K} (l : c ≤ c') (l' : H ≤ H') :
    numberFieldFinrankDef_93 n c H G → numberFieldFinrankDef_93 n c' H' G := fun ⟨L, R, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537, x, t, χ, a, b, d, e, f, g, h⟩ =>
  ⟨L, R, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537, x, t, χ, a.trans l, b, d, e, f, g.trans l, fun α => AuxNs3133.aux_sym_1403 l' (h α)⟩

theorem AuxNs6908.aux_sym_5955 {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → aux_sym_123 N A) (P) : aux_sym_2921 (aux_sym_10091 f G) P = f (aux_sym_2921 G P) :=
  DFunLike.congr_fun (ringHom_ext' (RingHom.ext_int _ _) fun u => by simp [aux_sym_2921, aux_sym_10091, coeff_map] : aux_sym_2921 (aux_sym_10091 f G) = f.comp (aux_sym_2921 G)) P

theorem aux_lem_25710 : AlgHomStruct → auxDef_6631 → ringHomAlgHomDef_46 → numberFieldMvpolyFinrankDef_20 → auxDef_10629 → mvpolyAevalDef_40 → numberFieldMvpolyFinrankDef_116 → numberFieldFinrankDef_83 := by
  intro o aux_sym_2758 fb aux_sym_5344 aux_sym_8265 gt sp N n d q r
  obtain ⟨ι, _, G, hom, cf, aux_sym_625⟩ := AuxNs760.aux_decl (Fin N) (Fin q) d
  obtain ⟨e⟩ := aux_sym_2758 N (N - (n + 1)) d (Fin q)
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have aux_sym_1573 : ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : ι → F), auxDef_3249 (N - (n + 1)) O (aux_sym_347 G y) ↔
      (∀ j α, aeval y ((G j).coeff α) ∈ O) ∧ ∃ l, O.valuation (aeval y (aux_sym_2921 G (e.φ l))) = 1 := fun F _ _ O y => by
    rw [e.good F O (aux_sym_347 G y) fun j => (hom j).map _]
    exact and_congr (forall₂_congr fun j α => by rw [aux_sym_347, aux_sym_10091, coeff_map]; rfl) (exists_congr fun l => by rw [aux_sym_347, AuxNs6908.aux_sym_5955]; rfl)
  obtain ⟨c, hc⟩ := o.aux_sym_2625 ι (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → auxDef_5538 n d (aux_sym_347 G y) →
    (E.aux_sym_10349 M fun O => auxDef_3249 (N - (n + 1)) O (aux_sym_347 G y)) → numberFieldFinrankDef_93 n c (c * ((M : ℝ) * |(discr F : ℝ)|) ^ c) (aux_sym_347 G y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact AuxNs6908.up le (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le) (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg)
        (h hr M M0 p go)) (by
    intro K _ _ y top
    by_cases aux_sym_3843 : auxDef_5538 n d (aux_sym_347 G y)
    swap
    · obtain ⟨u, u0, h⟩ := gt N n d K (Fin q) ι y G top hom
      exact ⟨u, 0, u0, fun F _ _ y' k ne _ _ _ p => absurd (h F y' k ne p) aux_sym_3843⟩
    obtain ⟨fa, R, _, _, x, g1, g2, aux_sym_8244, aux_sym_10718⟩ := aux_sym_3843
    obtain ⟨pt, -, -, up⟩ := aux_sym_8265 N d K R (Fin q) _ x fa.1 g1
    obtain ⟨⟨R', _, _, j, aux_sym_6083⟩, up⟩ := up (AlgebraicClosure K) (algebraMap K _)
    obtain ⟨p, m, τ, π, ind, h_step_47251, aux_sym_3724, fr⟩ := fb N n d K R R' (Fin q) ι y _ x j top fa pt g2 aux_sym_8244 aux_sym_10718 aux_sym_6083
    obtain ⟨u₀, w, u0, hw⟩ := AuxNs674.den top τ
    replace hw : ∀ a, aeval y (w a) = aeval y u₀ * τ a := fun a => (hw a).symm.trans (mul_comm _ _)
    obtain ⟨u', a', aux_sym_8753, h1⟩ := aux_sym_5344 K ι e.t p m y (fun l => aux_sym_2921 G (e.φ l)) τ π top ind h_step_47251 (fun O v => by
      have t : ((∀ i, y i ∈ O) ∧ auxDef_3249 (N - (n + 1)) O (aux_sym_347 G y)) ↔
          (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (aux_sym_2921 G (e.φ l))) = 1 :=
        and_congr_right fun h => (aux_sym_1573 K O y).trans (and_iff_right fun _ _ => aux_sym_208 v h _)
      have := fr O v
      rwa [t] at this) u₀ w r hw
    obtain ⟨u, u1, h2⟩ := sp N n d K (Fin q) ι y G top hom p τ u₀ w R' _ hw (up R' j aux_sym_8244 aux_sym_6083).1 (aux_sym_6083.2.2.trans g2) aux_sym_3724
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨c, h_step_42661, h3⟩ := aux_sym_373 a' one_pos b'
    refine ⟨u * u' * u₀, c, by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero u1 aux_sym_8753) u0, fun F _ _ y' h ne hr M M0 p' go => ?_⟩
    rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at ne
    obtain ⟨H, H1, l1, aux_sym_1247⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    refine AuxNs6908.up h_step_42661 aux_sym_1247 (h2 F y' H hr H1 h (by rw [map_mul]; exact mul_ne_zero ne.1.1 ne.2) (fun a => AuxNs3133.aux_sym_1403 (l1 _ (h1 F y' M hr M0 h
      (by rw [map_mul]; exact mul_ne_zero ne.1.2 ne.2) (fun O v => ((aux_sym_1573 F O y').1 (go O v)).imp_left fun k i => ?_) a))
      (o.fld_2969 F _).1) p')
    obtain ⟨j, α, t⟩ := cf i
    have := k j α
    rwa [t, aeval_X] at this)
  refine ⟨c, fun K _ _ hr M G' M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ := aux_sym_625 K G' p.1.1
  exact hc K y hr M M0 p go

end aux_sym_7646.B
