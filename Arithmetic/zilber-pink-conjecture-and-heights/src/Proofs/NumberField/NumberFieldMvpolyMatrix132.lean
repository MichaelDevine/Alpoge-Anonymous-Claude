import Proofs.NumberField.NumberFieldMvpolyMatrixMem5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.AuxNs195
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 aux_sym_1752 IsLocalRing
open Subring (inclusion)
open aux_sym_7961 (AuxNs199 aux_sym_10149)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {l N : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} {p : ℕ} [hp : Fact p.Prime] {v : aux_sym_360 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.AuxStruct249 v M R} {δ' : W.AuxStruct249 v M' R'} {a : AuxStruct121 v C s M} {b : AuxStruct121 v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : aux_sym_3583 D.n ℝ} {α : aux_sym_5046 D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem aux_sym_6317 (aux_sym_3403 : matrixRingHomDef_5) (aux_sym_7045 : auxDef_13510) (aux_sym_9403 : powerSeriesRingHomComplexDef) (aux_sym_5928 : auxDef_10081) (aux_sym_5310 : derivationRingHomDef_4) : aux_sym_6541 := by
  intro D C s K W l H N A p hp v P r m c 𝔱 den M cp a ⟨R, _, δ, ι, h⟩ U hU x y hy E n b g t u
  haveI := of_complex_lem_802 v.V
  choose g₀ e₀ using fun l => h.cp.2.2.1 (g l)
  have aux_sym_4713 : ∀ z : a.R →+* v.V, IsUnit (∑ l, b l * z (g l)) ↔ ∑ l, residue _ (b l) * residue _ (z (ι (g₀ l))) ≠ 0 := fun z => by
    simp only [← residue_ne_zero_iff_isUnit, map_sum, map_mul, fun l => aux_eq_lem_5129 (aux_sym_1466 z (e₀ l))]
  have t := aux_sym_4421 h t
  have aux_sym_4369 := aux_lem_9502 A aux_sym_3403 δ
  obtain ⟨Q, _, η, η', cm, -, e, -, un, -⟩ := aux_sym_5310 δ.S (MvPolynomial (Fin n) δ.S) R MvPolynomial.C δ.lam
  have aux_sym_8374 : ∀ (ζ : Q →+* ResidueField v.V) (z : a.R →+* v.V) (ε : δ.S →+* v.V), ζ.comp η = (residue _).comp (eval₂Hom ε b) →
      ζ.comp η' = (residue _).comp (z.comp ι) → (ζ (∑ l, η (X l) * η' (g₀ l)) ≠ 0 ↔ IsUnit (∑ l, b l * z (g l))) := fun ζ z ε e e' => by
    have e : ∀ q, ζ (η q) = _ := RingHom.congr_fun e
    have e' : ∀ q, ζ (η' q) = _ := RingHom.congr_fun e'
    simp only [aux_sym_4713, map_sum, map_mul, e, e', RingHom.comp_apply, eval₂Hom_X']
  obtain ⟨ζ, aux_sym_7014, aux_sym_619⟩ := un _ ((residue _).comp (eval₂Hom ((x.comp ι).comp δ.lam) b)) ((residue _).comp (x.comp ι))
    (RingHom.ext fun q => congrArg (residue v.V) (eval₂Hom_C _ _ q))
  obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := (aux_sym_5928 _ Unit (fun _ => Q) (fun _ => η) fun _ => e aux_sym_4369).1 () _ (RingHom.ker ζ) (RingHom.ker_isPrime ζ)
    ((aux_sym_8374 ζ x _ aux_sym_7014 aux_sym_619).2 u)
  obtain ⟨lv, le, k, h_step_24209, aux_sym_5270, aux_sym_5736, op⟩ := δ.aux_sym_8942.aux_sym_10587
  have aux_sym_878 : k ∈ W.B v.V.toSubring (3 * M) (W.i δ.j) :=
    (op 1 (one_mem _)).elim fun n u => ⟨h_step_24209, IsIntegral.of_pow n.succ_pos (mul_one (k ^ (n + 1)) ▸ u)⟩
  obtain ⟨G, aux_sym_4394, h_step_15452⟩ := P.aux_sym_2759 _ _ lv k aux_sym_878
  have ch : ∀ {y} {ε : δ.S →+* v.V}, W.aux_sym_3628 y (aux_sym_5049 v ε) → AuxStruct76 v C (W.i δ.j) y := fun t => A.aux_sym_78 (ε := RingHom.comp _ (inclusion δ.aux_sym_8942.le)) (t.aux_sym_81 δ.aux_sym_8942.le)
  have key : ∃ (n : ℕ) (f : _), aux_sym_5701 v C (3 * M) (W.i δ.j) f ∧ ∀ y (ε : δ.S →+* v.V), W.aux_sym_3628 y (aux_sym_5049 v ε) → f y = G y ^ n * eval₂Hom ε b β := by
    clear aux_sym_8407 aux_sym_6691
    induction β using MvPolynomial.induction_on with
    | C q =>
      obtain ⟨n, u⟩ := op q q.2
      obtain ⟨f, B, e⟩ := P.aux_sym_2759 _ _ lv _ ⟨mul_mem (pow_mem h_step_24209 _) (le q.2), u⟩
      exact ⟨n + 1, f, B, fun y ε t => by
        rw [eval₂Hom_C]; exact (e y t.aux_sym_208 (ch t).2.1).aux_lem_361 (((h_step_15452 y t.aux_sym_208 (ch t).2.1).pow _).mul (t q))⟩
    | add q q' i i' =>
      obtain ⟨n, f, B, e⟩ := i
      obtain ⟨n', f', B', e'⟩ := i'
      exact ⟨n + n', _, (aux_lem_26684 (aux_lem_26684 B (aux_lem_26616 aux_sym_4394 n')).2 (aux_lem_26684 B' (aux_lem_26616 aux_sym_4394 n)).2).1, fun y ε t => by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, e y ε t, e' y ε t, map_add]; push_cast; ring⟩
    | mul_X q l i =>
      obtain ⟨n, f, B, e⟩ := i
      exact ⟨n, _, (aux_lem_26684 B (aux_lem_7078 (b l))).2, fun y ε t => by
        simp only [Pi.mul_apply, e y ε t, map_mul, eval₂Hom_X']; push_cast; ring⟩
  obtain ⟨n', f, aux_sym_5171, aux_sym_4167⟩ := key
  have aux_sym_2778 : ∃ y ∈ D.aux_sym_179 U c, AuxStruct76 v C (W.i δ.j) y ∧ v.V.valuation ((f * G) y) = 1 := by
    have c := ch (ε := (x.comp ι).comp δ.lam) t
    obtain ⟨z, h_step_9564, aux_sym_3994⟩ := (aux_iff_lem_1181 c.1).1 (aux_lem_21902 (aux_le_lem_1590 A c aux_sym_878.2) (aux_le_lem_8333 (sup_le (le_of_ring_hom_subring_lem (ε := (x.comp ι).comp δ.lam) t) (aux_le_lem_10236 A c.1)) aux_sym_5736))
    have g1 := aux_decl_395 (aux_sym_4394.1 y c) h_step_9564 (by rw [((h_step_15452 y c.1 c.2.1).mul aux_sym_3994).aux_lem_361 (mul_inv_cancel₀ aux_sym_5270 ▸ aux_sym_3901 c.1), map_one])
    refine ⟨y, hy, c, ?_⟩
    rw [Pi.mul_apply, aux_sym_4167 y ((x.comp ι).comp δ.lam) t, map_mul, map_mul, map_pow, g1, aux_decl_686.1 fun w => aux_sym_8407 ((RingHom.congr_fun aux_sym_7014 β).trans w)]
    simp
  have aux_sym_1728 := (aux_lem_26684 aux_sym_5171 aux_sym_4394).2
  obtain ⟨j, α, a1, a2, a3, aux_sym_6438, c', w⟩ := den M cp U hU _ _ _ aux_sym_1728 aux_sym_1728 (fun _ => rfl) aux_sym_2778 aux_sym_2778
  have w := aux_decl_395 (aux_sym_1728.1 _ c') (aux_sym_1728.1 _ c') w
  have g1 := aux_decl_395 (aux_sym_4394.1 _ c') (aux_sym_5171.1 _ c') (mul_comm (f _) _ ▸ w)
  obtain ⟨ε, t'⟩ := ring_hom_exists_lem (S := δ.S) v fun q u => (op q u).elim fun _ u => (aux_iff_lem_1181 c'.1).1 (aux_mem_lem_1713 aux_sym_5270 ((aux_iff_lem_1181 c'.1).2
    ⟨_, (v.V.valuation_le_one_iff _).1 (by rw [map_inv₀, g1, inv_one]), A.aux_decl_130 (h_step_15452 _ c'.1 c'.2.1) fun e => by simp [e] at g1⟩) (aux_le_lem_1590 A c' u))
  obtain ⟨ζ', aux_sym_2634, aux_sym_6603⟩ := aux_sym_6691 _ ((residue _).comp (eval₂Hom ε b)) (aux_decl_686.2 (by
    simpa only [Pi.mul_apply, aux_sym_4167 _ ε t', map_mul, map_pow, g1, one_pow, one_mul, mul_one] using w))
  obtain ⟨x₁, ⟨rfl, h_step_14060⟩, -⟩ := (aux_sym_9403 _ _ _ aux_sym_4369).1 v.V ε (ζ'.comp η') (by
    rw [RingHom.comp_assoc, ← cm, ← RingHom.comp_assoc, aux_sym_2634]; exact RingHom.ext fun q => congrArg (residue v.V) (eval₂Hom_C _ _ q))
  obtain ⟨x', rfl, E', o⟩ := on aux_sym_7045 P h (x₀ := x₁) t'
  exact ⟨α, x', E', ⟨⟨j, a1⟩, a2, a3, aux_sym_6438⟩, o, (aux_sym_8374 ζ' x' _ aux_sym_2634 h_step_14060.symm).1 aux_sym_6603⟩

end aux_sym_6671.aux_sym_2206.AuxNs195
