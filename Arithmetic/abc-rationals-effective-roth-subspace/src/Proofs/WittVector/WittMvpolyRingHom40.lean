import Proofs.WittVector.WittNumberFieldMvpoly55
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyRingHom7

section

noncomputable section

namespace aux_sym_4781.AuxNs4956

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def wittRingHomAlgHomDef_4 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    AuxStruct4 K (fun _ : ι × Fin d => n) →ₐ[K] AuxStruct4 K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* AuxStruct4 K (fun _ : ι × Fin d => n)) (c q.2 a) *
      aux_sym_3790 p (fun _ : ι × Fin d => n) K (q.1, a))

section h_step_22827

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {σ : Type} {dep : σ → ℕ}

private def auxDef_2662 (ω : σ → ℝ) (s : ℝ) : aux_sym_6310.aux_sym_6440 (AuxStruct4 K dep) where
  F γ := (submoduleDef_85 p dep K ω (s * γ)).toAddSubgroup
  one := by simpa using aux_mem_lem_1686 (zero_mem (submoduleDef_85 p dep K ω 0)) 0
  mul ha hb := by simpa [mul_add] using aux_mem_lem_745 ha hb

variable {p}

private theorem aux_mem_lem_440 (ω : σ → ℝ) (v : aux_sym_384 dep) :
    (X v : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω (ω v.1.1 * aux_sym_3308 p v) := by
  simp [aux_iff_lem_956, support_X, aux_sym_377, Finsupp.weight_single]

private theorem aux_mem_lem_1244 (ω : σ → ℝ) (x : K) : (C x : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω 0 := by
  rw [aux_iff_lem_956]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), aux_sym_377, map_zero]

private theorem aux_iff_lem_763 {ω : σ → ℝ} {s : ℝ} {γ : ℤ} {x : AuxStruct4 K dep} :
    x ∈ (auxDef_2662 p ω s).F γ ↔ x ∈ submoduleDef_85 p dep K ω (s * γ) := Iff.rfl

end h_step_22827

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {d n : ℕ}

private theorem mem_of_witt_lem_3 (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ)
    (v : aux_sym_384 fun _ : ι × Fin d => n) :
    wittRingHomAlgHomDef_4 p K ι d n c (X v) ∈
      submoduleDef_85 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (ω v.1.1.1 * aux_sym_3308 p v) := by
  let Φ := auxDef_2662 p (dep := fun _ : ι × Fin d => n) (K := K) (fun q => ω q.1)
    (ω v.1.1.1 * (p / p ^ n))
  have aux_sym_8921 (j : ℕ) : ω v.1.1.1 * (p / p ^ n) * ((1 * (p : ℤ) ^ j : ℤ) : ℝ) =
      ω v.1.1.1 * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    push_cast
    ring
  have huni (a : Fin d) : aux_sym_6310.aux_sym_3264 Φ 1 v.1.2 (aux_sym_3790 p (fun _ : ι × Fin d => n) K (v.1.1.1, a)) := by
    intro j _
    rw [aux_iff_lem_763, aux_sym_8921]
    simp only [aux_sym_3790, WittVector.coeff_mk]
    split_ifs with h
    · exact aux_mem_lem_440 (dep := fun _ : ι × Fin d => n) _ ⟨((v.1.1.1, a), j), h⟩
    · exact zero_mem _
  have hC (x : K) : algebraMap K (AuxStruct4 K fun _ : ι × Fin d => n) x ∈ Φ.F 0 := by
    rw [aux_iff_lem_763, Int.cast_zero, mul_zero, algebraMap_eq]
    exact aux_mem_lem_1244 _ x
  have aux_sym_10077 := aux_sym_6310.aux_sym_3264.aux_sym_47 hC c huni v.1.1.2 v.1.2 le_rfl
  rw [aux_iff_lem_763, aux_sym_8921] at aux_sym_10077
  rw [wittRingHomAlgHomDef_4, aux_lem_23598]
  exact aux_sym_10077

theorem mem_of_witt_prime_lem_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ) (a : aux_sym_87 (fun _ : ι × Fin d => n)) :
    wittRingHomAlgHomDef_4 p K ι d n c (monomial a 1) ∈
      submoduleDef_85 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (aux_sym_377 p (fun q => ω q.1) a) := by
  induction a using Finsupp.induction with
  | zero => simpa [aux_sym_377] using aux_mem_lem_1244 (p := p) (dep := fun _ : ι × Fin d => n) _ (1 : K)
  | single_add v k a _ _ ih =>
    rw [← one_mul (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow, aux_lem_25787]
    convert aux_mem_lem_745 (aux_mem_lem_1686 (mem_of_witt_lem_3 c ω v) k) ih using 2
    simp [aux_sym_377, Finsupp.weight_single]

theorem witt_alg_hom_of_prime_lem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (S : Type) [CommRing S] [Algebra K S]
    (z : aux_sym_3628 p (ι × Fin d) S) :
    (ev K (fun _ : ι × Fin d => n) z).comp (wittRingHomAlgHomDef_4 p K ι d n c) =
      ev K (fun _ : ι × Fin d => n)
        (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a)) := by
  rw [wittRingHomAlgHomDef_4]
  have aux_sym_5060 (Q : AuxStruct4 K (fun _ : ι × Fin d => n)) := aux_eq_lem_16167 (ev K (fun _ : ι × Fin d => n) z)
    (fun q => ∑ a : Fin d, WittVector.map (C : K →+* AuxStruct4 K (fun _ : ι × Fin d => n)) (c q.2 a) *
      aux_sym_3790 p (fun _ : ι × Fin d => n) K (q.1, a)) Q
  refine (AlgHom.ext aux_sym_5060).trans (aux_eq_lem_8218 fun q => ?_)
  simp only [aux_sym_3628.map, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => congr_arg₂ (· * ·) ?_
    (witt_lem_63 (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a))
  congr 1
  ext i
  simp [WittVector.map_coeff]

theorem coeff_sum_of_witt_lem_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d) :
    wittRingHomAlgHomDef_4 p K ι d n c (aux_sym_2528 p (fun _ : ι × Fin d => n) K (X q)) =
      aux_sym_2528 p (fun _ : ι × Fin d => n) K
        (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a)) := by
  have aux_sym_6647 : wittRingHomAlgHomDef_4 p K ι d n c ((aux_sym_3790 p (fun _ : ι × Fin d => n) K q).coeff 0) =
      ∑ a : Fin d, C ((c q.2 a).coeff 0) * (aux_sym_3790 p (fun _ : ι × Fin d => n) K (q.1, a)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [aux_sym_3790]
    · rw [AuxNs5079.coeff_eq_lem_45 hn, wittRingHomAlgHomDef_4, aux_lem_23598]
      dsimp only [AuxNs5079.auxDef_156]
      rw [← WittVector.constantCoeff_apply, map_sum]
      simp only [map_mul, WittVector.constantCoeff_apply, WittVector.map_coeff]
  simp only [aux_sym_2528, aeval_X, map_pow, aux_sym_6647, sum_pow_char_pow, map_sum, map_mul, mul_pow, aeval_C,
    algebraMap_eq]

end aux_sym_4781.AuxNs4956
