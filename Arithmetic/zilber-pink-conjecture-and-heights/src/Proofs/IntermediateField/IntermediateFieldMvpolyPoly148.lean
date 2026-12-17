import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe11
import Proofs.General.AuxLeLemmas198
import Proofs.IntermediateField.IntermediateFieldPadicPolyMem2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs3076
open aux_sym_6671 aux_sym_6671.L Matrix AuxNs924 IntermediateField Module
open aux_sym_6671.Top.U hiding aux_sym_10453
open aux_sym_6671.W (aux_sym_816 auxDef_194)
variable {F G : Sc} {R n m : ℕ} {D H : AuxStruct54}

theorem aux_lem_3335 : primeDef_121 := fun _ _ U ⟨_, f, _, ⟨_, _, p, _⟩, r, l, hr, aux_sym_1252, aux_sym_9828⟩ =>
  have := Fact.mk hr
  ⟨r, l, this, by omega, fun _ hy m => ⟨U, ⟨hy, f.1, m⟩, aux_sym_4354.aux_sym_7269 (aux_sym_4354.aux_lem_7415 hy) f p r aux_sym_9828⟩⟩
open MvPolynomial in
theorem aux_decl_149 (g : AuxStruct114 F) (un : auxDef_2013 F) (b : aux_sym_6058 R) {T : ℕ} (l : m + 1 ≤ R) (t : T ≤ R) {z : ℂ} (h : z ∈ Top.AuxNs6648.AuxNs78 m T) : aux_sym_1701 (F (F R)) z := by
  obtain ⟨c, h⟩ := Set.mem_iUnion.1 h
  have u : ∀ k, Fintype.card Unit ≤ aux_sym_9569^[k] R := fun k => (aux_sym_6691 (k := 1) b).trans (aux_sym_2349 k R)
  have v : ∀ k, 2 ≤ aux_sym_9569^[k] R := fun k => (aux_sym_6691 b).trans (aux_sym_2349 k R)
  have i : ∀ {a : ℤ}, a.natAbs ≤ R → AuxNs30 R (C (a : ℂ) : MvPolynomial Unit ℂ) := fun p =>
    mvpoly_lem_295 (aux_lem_17504 (by rw [Int.abs_eq_natAbs]; exact_mod_cast p) (aux_sym_6691 b))
  have p := sum_of_card_lem_2 (s := Finset.univ) (((Finset.card_fin _).trans_le l).trans (aux_sym_2349 20 R)) fun (x : Fin (m + 1)) _ =>
    aux_lem_8308 (u 12) (aux_sym_2248 (i (a := (c x : ℕ)) ((c x).2.le.trans t)) (aux_sym_2349 12 R)) (prod_mem_lem_28 (s := Finset.univ.erase x) (u 4)
      (Finset.card_erase_le.trans (((Finset.card_fin _).trans_le l).trans (aux_sym_2349 4 R))) fun j _ =>
        sum_of_card_lem_2 (s := Finset.univ) (f := ![X (), C ((-(j : ℕ) : ℤ) : ℂ)]) (v 0) fun a _ => by
          fin_cases a
          exacts [aux_sym_10128 (aux_sym_6691 b) (), i (by have := j.2; omega)]) (v 12)
  generalize e : (∑ x : Fin (m + 1), _ : MvPolynomial Unit ℂ) = P at p
  replace e : ∀ y, eval y P = Polynomial.aeval (y ()) (Top.AuxNs6648.G fun i => c i) := fun y => by simp [← e, Top.AuxNs6648.complex_aeval_eq_lem, sub_eq_add_neg]
  exact (un _ Unit (aux_sym_8675 g b) (aux_sym_6691 (k := 1) (aux_sym_8675 g b))).1 {P} (fun _ => z) (fun _ q => q ▸ aux_sym_2248 p (aux_le_lem_6280 g b (k := 24)))
    ((((Top.AuxNs6648.G fun i => c i).rootSet_finite ℂ).countable.preimage_of_injOn (f := fun y : Unit → ℂ => y ())
      fun _ _ _ _ t => _root_.funext fun _ => t).mono
      fun y q => show y () ∈ _ from (Polynomial.mem_rootSet_of_ne (Polynomial.mem_rootSet.1 h).1).2 ((e y).symm.trans (q P rfl))) (fun _ q => q ▸ (e _).trans (Polynomial.mem_rootSet.1 h).2) ()
theorem aux_sym_7269 (h : aux_sym_10637 F G) (un : auxDef_2013 F) : auxDef_10264 G := fun R s n b l c => by
  have k : s.sup (fun E => finrank ℚ E) ≤ A 1 R := Finset.sup_le fun E m => by
    have e : adjoin ℚ {z ∈ E | aux_sym_1701 R z} = E := le_antisymm (adjoin_le_iff.2 fun _ a => a.1) (c E m).2
    obtain ⟨-, -, _, -, -, -, -, q⟩ := K.AuxNs366.aux_sym_4696 R {z ∈ E | aux_sym_1701 R z} b fun _ a => a.2
    rw [e] at q
    have := (c E m).1.1
    exact (@q {}).1
  obtain ⟨r, p, r1, r2⟩ := Nat.exists_prime_lt_and_le_two_mul (n * n + n * s.sup (fun E => finrank ℚ E) + 4) (by omega)
  have aux_sym_6544 : n * n ≤ A 2 R := AuxNs4961.aux_sym_255 b (AuxNs4961.aux_sym_151 l) (AuxNs4961.aux_sym_151 l)
  replace r2 : r ≤ A 5 R := r2.trans (AuxNs4961.aux_sym_255 b (AuxNs4961.aux_sym_2745 b (by decide)) (AuxNs4961.ad b (AuxNs4961.ad b aux_sym_6544 (AuxNs4961.aux_sym_255 b (AuxNs4961.aux_sym_151 l) k)) (AuxNs4961.aux_sym_2745 b (by decide))))
  replace aux_sym_6544 := AuxNs4961.ad b aux_sym_6544 (AuxNs4961.aux_sym_2745 b (by decide : 1 ≤ _))
  obtain ⟨E, e, a1, a2, a3, aux_sym_6438⟩ := Top.AuxNs6648.poly_finrank_le_of_prime_lem s n (fun E m => (c E m).1) r1.le p
  refine ⟨r, (AuxNs4961.up r2).trans (h.aux_sym_6807 R), E, p, a1, a2, e.le.trans (adjoin_le_iff.2 fun z q => ?_), a3, aux_sym_6438⟩
  have aux_sym_7014 : z ∈ E := e.ge (subset_adjoin _ _ q)
  rcases q with (q | q) | q
  · exact subset_adjoin _ _ ⟨aux_sym_7014, aux_sym_8505 (aux_decl_149 h.1 un (aux_sym_8675 h.1 b) (aux_sym_6544.trans (aux_sym_5572 h.1 R)) ((AuxNs4961.aux_sym_9569 b r2 (AuxNs4961.up aux_sym_6544)).trans (aux_sym_5572 h.1 R)) q) (h.aux_sym_333 R 3)⟩
  · refine subset_adjoin _ _ ⟨aux_sym_7014, aux_sym_8505 (R := 4 * r) ⟨Polynomial.X ^ (4 * r) - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by omega) 1,
      Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, by simpa using (Polynomial.mem_rootSet.1 q).2⟩
      ((AuxNs4961.up (AuxNs4961.aux_sym_255 b (AuxNs4961.aux_sym_2745 b (by decide)) r2)).trans (h.aux_sym_6807 R))⟩
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]
    split_ifs <;> omega
  · obtain ⟨E', q⟩ := Set.mem_iUnion.1 q
    exact adjoin.mono ℚ {z ∈ E'.1 | aux_sym_1701 R z} {z ∈ E | aux_sym_1701 (G R) z} (fun _ a => ⟨(aux_sym_6438 _ E'.2).1 a.1, aux_sym_8505 a.2 (h.aux_sym_333 R 0)⟩) ((c _ E'.2).2 q)

end aux_sym_4729.aux_sym_5021.AuxNs3076
