import Proofs.WittVector.WittMvpolyFinsetEq
import Proofs.WittVector.WittMvpolyRingHom7

open MvPolynomial
namespace aux_sym_5167.AuxNs2379
open aux_sym_4249.AuxNs4096.aux_sym_9450

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_eq_of_coeff_lem_10 [CharP S p] {w : WittVector p S}
    (hw : w.coeff 0 = 0) (k : ℕ) : ∃ y, w ^ k = WittVector.verschiebung^[k] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    have h_step_16748 : w = WittVector.verschiebung^[1] (w.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hw
    have h := WittVector.iterate_verschiebung_mul y (w.shift 1) k 1
    rw [← h_step_16748, ← hy, ← pow_succ] at h
    exact ⟨_, h⟩

private theorem witt_eq_zero_lem_2 (n : ℕ) (y d : WittVector p S) :
    WittVector.truncate n (WittVector.verschiebung^[n] y * d) = 0 :=
  RingHom.mem_ker.1 <| (WittVector.mem_ker_truncate n _).2 fun j hj => by
    rw [WittVector.iterate_verschiebung_mul_left,
      WittVector.iterate_verschiebung_coeff_eq_zero _ hj]

private theorem witt_coeff_exists_lem [CharP S p] (u : WittVector p S) (e m : ℕ) :
    ∃ c, WittVector.truncate (m + 1) (WittVector.teichmuller p (u.coeff 0) ^ (e + m)) =
      WittVector.truncate (m + 1) (u ^ e * c) := by
  have hw : (WittVector.teichmuller p (u.coeff 0) - u).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero u (WittVector.teichmuller p (u.coeff 0) - u)
    rw [add_sub_cancel, WittVector.teichmuller_coeff_zero] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := witt_eq_of_coeff_lem_10 hw (m + 1)
  have hmem : (u + (WittVector.teichmuller p (u.coeff 0) - u)) ^ (e + m) ∈
      Ideal.span {u ^ e, (WittVector.teichmuller p (u.coeff 0) - u) ^ (m + 1)} :=
    Ideal.add_pow_mem_of_pow_mem_of_le (m := e) (n := m + 1) _ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (by omega)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hcd
  rw [← hcd, map_add, hy, mul_comm d, witt_eq_zero_lem_2, add_zero, mul_comm c]

private theorem witt_eq_of_ring_hom_lem_4 {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ}
    {a b : WittVector p S} (h : WittVector.truncate n a = WittVector.truncate n b) :
    WittVector.truncate n (WittVector.map f a) = WittVector.truncate n (WittVector.map f b) :=
  AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => by
    rw [WittVector.map_coeff, WittVector.map_coeff, AuxNs5079.witt_coeff_iff_lem_4.1 h j hj]

end Witt

section AuxStruct286
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]

private theorem witt_lem_6 {ι : Type} {dep : ι → ℕ} (a : S) (J : aux_sym_87 dep) :
    ev K dep (fun l => WittVector.teichmuller p (C a) * aux_sym_3790 p dep S l) (monomial J 1) =
      monomial J (a ^ AuxNs2445.wt p J) := by
  have h : ∀ v : aux_sym_384 dep, (WittVector.teichmuller p (C a) * aux_sym_3790 p dep S v.1.1).coeff v.1.2 =
      C a ^ p ^ v.1.2 * X v := fun v => by
    rw [aux_sym_6310.witt_coeff_eq_lem_31, AuxNs5079.coeff_lem_88]
  rw [ev, aeval_monomial, map_one, one_mul, monomial_eq]
  simp only [h, mul_pow, ← pow_mul, Finsupp.prod_mul, map_pow]
  congr 1
  rw [Finsupp.prod, AuxNs2445.wt, Finsupp.weight_apply, Finsupp.sum,
    Finset.prod_pow_eq_pow_sum]
  simp only [smul_eq_mul, mul_comm]

private theorem eq_of_witt_matrix_lem_9 {n : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p K))
    (t : WittVector p S) (z : Fin n → WittVector p S) :
    aux_sym_6310.aux_sym_47 B (fun i => t * z i) = fun i => t * aux_sym_6310.aux_sym_47 B z i :=
  Matrix.mulVec_smul _ t z

end AuxStruct286

section Subst
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

private abbrev AuxNs3636 (K : Type) [Field K] (m : ℕ) : Type := AuxStruct4 K (auxDef_2553 3 (m + 1))

private abbrev auxDef_5244 (K : Type) [Field K] (m : ℕ) : Type :=
  AuxStruct4 (AuxNs3636 K m) (auxDef_2553 2 (m + 1))

private theorem witt_ring_hom_eq_of_matrix_lem (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (hB : B' * B = 1) (e : ℕ) :
    ∃ φ : AuxNs3636 K m →ₐ[K] auxDef_5244 K m,
      φ (X (aux_decl_227 m)) = C (X (aux_decl_227 m)) ∧ ∀ Q : AuxStruct4 K (auxDef_2553 2 (m + 1)),
        φ (ev K _ (aux_sym_6310.aux_sym_47 B' (aux_sym_2671 p K m e)) Q) =
          ev K _ (aux_sym_3628.map (IsScalarTower.toAlgHom K (AuxNs3636 K m) (auxDef_5244 K m) : _ →+* _)
                (aux_sym_6310.aux_sym_47 B' (aux_sym_2671 p K m e)) +
            fun l => WittVector.teichmuller p (C (X (aux_decl_227 m) ^ (e + m)) : auxDef_5244 K m) *
              aux_sym_3790 p (auxDef_2553 2 (m + 1)) (AuxNs3636 K m) l) Q := by
  obtain ⟨c, hc⟩ := witt_coeff_exists_lem (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1) e m
  have hu : (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1).coeff 0 = X (aux_decl_227 m) := AuxNs5079.coeff_lem_88 (aux_decl_227 m)
  rw [hu] at hc
  set incl : AuxNs3636 K m →+* auxDef_5244 K m :=
    ↑(IsScalarTower.toAlgHom K (AuxNs3636 K m) (auxDef_5244 K m)) with hincl
  set ε := aux_sym_3790 p (auxDef_2553 2 (m + 1)) (AuxNs3636 K m)
  set t := WittVector.teichmuller p (C (X (aux_decl_227 m) ^ (e + m)) : auxDef_5244 K m) with ht
  have h_step_49925 : WittVector.truncate (m + 1) t = WittVector.truncate (m + 1)
      (WittVector.map incl (aux_sym_3790 p _ K 1) ^ e * WittVector.map incl c) := by
    have h := witt_eq_of_ring_hom_lem_4 incl hc
    simp only [map_mul, map_pow, WittVector.map_teichmuller] at h
    rw [map_mul, map_pow, ← h, ht]
    simp [hincl, algebraMap_eq]
  set z : aux_sym_3628 p (Fin 3) (auxDef_5244 K m) :=
    ![WittVector.map incl (aux_sym_3790 p _ K 0) + t * aux_sym_6310.aux_sym_47 B ε 1,
      WittVector.map incl (aux_sym_3790 p _ K 1),
      WittVector.map incl (aux_sym_3790 p _ K 2) + WittVector.map incl c * aux_sym_6310.aux_sym_47 B ε 0] with hz
  have h_step_15789 : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (ev K (auxDef_2553 3 (m + 1)) z : AuxNs3636 K m →+* _) (aux_sym_3790 p _ K l)) =
        WittVector.truncate (m + 1) (z l) := witt_lem_63 z
  refine ⟨ev K _ z, ?_, fun Q => ?_⟩
  · rw [aux_lem_23598]
    simp [aux_decl_227, hz, WittVector.map_coeff, hu, hincl]
  rw [aux_eq_lem_16167]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => ?_) Q
  simp only [aux_sym_3628.map, Pi.add_apply, auxDef_2553]
  have hshift : t * ε l = aux_sym_6310.aux_sym_47 B' (fun i => t * aux_sym_6310.aux_sym_47 B ε i) l := by
    rw [eq_of_witt_matrix_lem_9, aux_sym_6310.aux_sym_2966, hB, aux_sym_6310.aux_sym_324]
  rw [aux_sym_6310.aux_lem_148, aux_sym_6310.aux_lem_148, hshift, ← congrFun (aux_sym_6310.aux_eq_lem_4112 B' _ _) l]
  refine aux_sym_6310.witt_eq_of_matrix_lem B' (fun i => ?_) l
  fin_cases i
  · simp only [Fin.zero_eta, aux_sym_2671, Matrix.cons_val_zero, map_mul, map_pow, map_add, h_step_15789,
      h_step_49925]
    rw [hz]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero, map_add, map_mul]
    ring
  · simp only [Fin.mk_one, aux_sym_2671, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h_step_15789, hz]
    rfl

end Subst

theorem aux_lem_10954 : auxDef_5921 := by
  intro p _ K _ _ m B B' e g P I hB hP
  obtain ⟨φ, h_step_13949, hφ⟩ := witt_ring_hom_eq_of_matrix_lem (m := m) B B' hB e
  have hdvd := map_dvd φ hP
  rw [map_pow, h_step_13949, hφ P, aux_decl_174 _ _ P subset_rfl, ← map_pow, C_dvd_iff_dvd_coeff] at hdvd
  have h := hdvd I
  simp only [← aux_eq_lem_16167, witt_lem_6, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    C_mul_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at h
  split_ifs at h with hI
  · rwa [← aux_eq_lem_10287, ← pow_mul, mul_comm] at h
  · rw [aux_eq_lem_4613, notMem_support_iff.1 hI, map_zero, mul_zero]
    exact dvd_zero _

end aux_sym_5167.AuxNs2379
