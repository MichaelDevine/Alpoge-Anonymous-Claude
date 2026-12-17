module
public import Proofs.WittVector.WittMvpolySubmodule2
public import Proofs.WittVector.WittMvpolyAlgHom5

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270
open MvPolynomial aux_sym_6310

section aux_sym_3679
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ} {a a' b b' : WittVector p S}

structure aux_sym_7087 (Φ : aux_sym_6310.aux_sym_6440 S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : aux_sym_3264 Φ 0 m b
  diff : aux_sym_3264 Φ (-1) m (a - b)

theorem aux_sym_7087.left (hm : Monotone Φ.F) (h : aux_sym_7087 Φ m a b) : aux_sym_3264 Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base

theorem aux_sym_7087.aux_sym_60 (h : aux_sym_7087 Φ m a b) (h' : aux_sym_7087 Φ m a' b') : aux_sym_7087 Φ m (a - a') (b - b') := by
  refine ⟨by simpa [sub_eq_add_neg] using h.base.add h'.base.aux_sym_191, ?_⟩
  have : a - a' - (b - b') = a - b + -(a' - b') := by ring
  rw [this]
  exact h.diff.add h'.diff.aux_sym_191

theorem aux_sym_7087.mul (hm : Monotone Φ.F) (h : aux_sym_7087 Φ m a b) (h' : aux_sym_7087 Φ m a' b') : aux_sym_7087 Φ m (a * a') (b * b') := by
  refine ⟨(h.base.mul h'.base).aux_lem_439 (by simp), ?_⟩
  have : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  rw [this]
  exact ((h.diff.mul (h'.left hm)).aux_lem_439 (by simp)).add ((h.base.mul h'.diff).aux_lem_439 (by simp))

theorem aux_sym_7087.pow (hm : Monotone Φ.F) (h : aux_sym_7087 Φ m a b) (e : ℕ) : aux_sym_7087 Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using aux_sym_3264.aux_sym_62, by simpa using aux_sym_3264.aux_sym_256⟩
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hm h
end aux_sym_3679

def aux_sym_187 (v : Fin 3) : Fin 3 → Fin 7 := ![![1, 0, 1] v, 4, 5]

def aux_sym_1303 : Fin 2 → Fin 7 := ![0, 1]

theorem aux_lem_28682 (v k : Fin 3) : aux_sym_187 v k ≠ 6 := by revert v k; decide
theorem aux_ne_lem_54 (k : Fin 2) : aux_sym_1303 k ≠ 6 := by revert k; decide
theorem aux_lem_14402 (v k : Fin 3) : aux_sym_187 v k ∈ aux_sym_62 := by revert v k; decide
theorem aux_mem_lem_929 (k : Fin 2) : aux_sym_1303 k ∈ aux_sym_62 := by revert k; decide

theorem aux_eq_lem_14224 {n : ℕ} {l : Fin 7} (h : l ≠ 6) : auxDef_13604 n l = n := ite_eq_right h
theorem aux_le_lem_5504 (m : ℕ) (l : Fin 7) : auxDef_13604 (m + 1) l ≤ m + 1 := by unfold auxDef_13604; split_ifs <;> omega
theorem aux_eq_lem_6314 (n : ℕ) (v k : Fin 3) : auxDef_2553 3 n k = auxDef_13604 n (aux_sym_187 v k) := (aux_eq_lem_14224 (aux_lem_28682 v k)).symm
theorem aux_eq_lem_9719 (n : ℕ) (k : Fin 2) : auxDef_2553 2 n k = auxDef_13604 n (aux_sym_1303 k) := (aux_eq_lem_14224 (aux_ne_lem_54 k)).symm

section ring
variable {A B : Type} [CommRing A] [CommRing B] (v : Fin 3) (e : ℕ)

def aux_decl_342 (w : Fin 7 → A) (k : Fin 2) : A := sig v e (fun i => w (aux_sym_187 v i)) (aux_sym_1303 k)

theorem aux_eq_lem_947 (f : A →+* B) (z : Fin 3 → A) (k : Fin 2) :
    f (sig v e z (aux_sym_1303 k)) = sig v e (fun i => f (z i)) (aux_sym_1303 k) := by
  fin_cases v <;> fin_cases k <;> simp [sig, aux_sym_1303]

theorem eq_of_ring_hom_lem_167 (f : A →+* B) (w : Fin 7 → A) (k : Fin 2) : f (aux_decl_342 v e w k) = aux_decl_342 v e (fun l => f (w l)) k :=
  aux_eq_lem_947 v e f _ k

theorem aux_eq_lem_856 (z : Fin 3 → A) (k : Fin 2) : aux_decl_342 v e (sig v e z) k = sig v e z (aux_sym_1303 k) := by
  have : (fun i => sig v e z (aux_sym_187 v i)) = z := by
    funext i
    fin_cases v <;> fin_cases i <;> rfl
  rw [aux_decl_342, this]
end ring

section aux_sym_4638
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ} (v : Fin 3) (e : ℕ)

theorem of_witt_lem_23 (hm : Monotone Φ.F) {z : Fin 3 → WittVector p S} (hz : ∀ i, aux_sym_3264 Φ 1 m (z i)) (k : Fin 2) :
    aux_sym_3264 Φ (e + 1 : ℕ) m (sig v e z (aux_sym_1303 k)) := by
  have h0 : aux_sym_3264 Φ (e + 1 : ℕ) m (z 0) := (hz 0).mono hm (by omega)
  have h1 : aux_sym_3264 Φ (e + 1 : ℕ) m (z 1 ^ e * z 2) := (((hz 1).pow e).mul (hz 2)).aux_lem_439 (by simp)
  have h2 : aux_sym_3264 Φ (e + 1 : ℕ) m (z 1 ^ e * z 2 - z 0) := by rw [sub_eq_add_neg]; exact h1.add h0.aux_sym_191
  fin_cases v <;> fin_cases k <;> assumption

theorem of_witt_lem_35 (hm : Monotone Φ.F) {z z' : Fin 3 → WittVector p S} (hz : ∀ i, aux_sym_7087 Φ m (z i) (z' i)) (k : Fin 2) :
    aux_sym_7087 Φ m (sig v e z (aux_sym_1303 k)) (sig v e z' (aux_sym_1303 k)) := by
  have h0 := hz 0
  have h1 := ((hz 1).pow hm e).mul hm (hz 2)
  have h2 := h1.aux_sym_60 h0
  fin_cases v <;> fin_cases k <;> assumption
end aux_sym_4638

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (p K m) in
def aux_sym_36 : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_13604 (m + 1))) :=
  fun k => aux_sym_3790 p (auxDef_13604 (m + 1)) K (aux_sym_1303 k) - aux_decl_342 v e (aux_sym_3790 p (auxDef_13604 (m + 1)) K) k

variable (K m) in
def aux_sym_10603 : AuxStruct4 K (auxDef_2553 3 (m + 1)) →ₐ[K] AuxStruct4 K (auxDef_13604 (m + 1)) := rename (aux_decl_674 (aux_sym_187 v) (aux_eq_lem_6314 (m + 1) v))

theorem aux_eq_lem_13721 (Q : AuxStruct4 K (auxDef_2553 2 (m + 1))) :
    aux_sym_10603 K m v (ev K _ (aux_sym_3591 p K m v e) Q) = ev K _ (aux_decl_342 v e (aux_sym_3790 p (auxDef_13604 (m + 1)) K)) Q := by
  rw [aux_eq_lem_16167]
  congr 2
  funext k
  have hx : aux_sym_3591 p K m v e k = sig v e (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K) (aux_sym_1303 k) := by fin_cases k <;> rfl
  rw [aux_sym_3628.map, hx, aux_eq_lem_947, aux_decl_342]
  congr 1
  funext i
  exact witt_alg_hom_lem (aux_eq_lem_6314 (m + 1) v) i

theorem aux_lem_25494 {l : Fin 7} (hl : l ≠ 6) :
    aux_sym_3264 (auxDef_1737 p (auxDef_13604 (m + 1)) K (m + 1) Finset.univ) 1 m (aux_sym_3790 p (auxDef_13604 (m + 1)) K l) := by
  simpa [aux_eq_lem_14224 hl] using mem_of_finset_lem_39 (p := p) (dep := auxDef_13604 (m + 1)) (K := K) (n := m + 1) Finset.univ l m

theorem finset_lem_24 (k : Fin 2) : aux_sym_3264 (auxDef_1737 p (auxDef_13604 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m
    (aux_decl_342 v e (aux_sym_3790 p (auxDef_13604 (m + 1)) K) k) :=
  of_witt_lem_23 v e aux_mono_lem_158 (fun i => aux_lem_25494 (aux_lem_28682 v i)) k

theorem finset_lem_5 (k : Fin 2) :
    aux_sym_3264 (auxDef_1737 p (auxDef_13604 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m (aux_sym_36 p K m v e k) := by
  rw [aux_sym_36, sub_eq_add_neg]
  exact ((aux_lem_25494 (aux_ne_lem_54 k)).mono aux_mono_lem_158 (by omega)).add (finset_lem_24 v e k).aux_sym_191

theorem ring_hom_lem_18 (y : aux_sym_3628 p (Fin 7) K) {l : Fin 7} (hl : l ≠ 6) (hl' : l ∈ aux_sym_62) :
    aux_sym_7087 (ringHomFinsetComapDef (auxDef_13604 (m + 1)) K (m + 1) aux_sym_62 y) m (aux_sym_3790 p (auxDef_13604 (m + 1)) K l)
      (aux_sym_3628.map (C : K →+* AuxStruct4 K (auxDef_13604 (m + 1))) y l) := by
  refine ⟨aux_sym_3264.aux_sym_2745 (alg_hom_mem_lem_63 y) (y l), ?_⟩
  simpa [aux_eq_lem_14224 hl, hl'] using ring_hom_mem_of_finset_lem (dep := auxDef_13604 (m + 1)) (n := m + 1) aux_sym_62 y l (m := m)
    (by rw [aux_eq_lem_14224 hl]; omega)

theorem aux_lem_1201 (z : Fin 3 → ℤ) (k : Fin 2) :
    aux_sym_3264 (ringHomFinsetComapDef (auxDef_13604 (m + 1)) K (m + 1) aux_sym_62 (wittDef_21 p K (sig v e z))) (-1) m (aux_sym_36 p K m v e k) := by
  set y := wittDef_21 p K (sig v e z) with hy
  have h1 := ring_hom_lem_18 (m := m) y (aux_ne_lem_54 k) (aux_mem_lem_929 k)
  have h2 := of_witt_lem_35 v e (aux_mono_lem_84 y) (fun i => ring_hom_lem_18 (m := m) y (aux_lem_28682 v i) (aux_lem_14402 v i)) k
  have h3 := (h1.aux_sym_60 h2).diff
  have h4 : aux_decl_342 v e (aux_sym_3628.map (C : K →+* AuxStruct4 K (auxDef_13604 (m + 1))) y) k = aux_sym_3628.map (C : K →+* AuxStruct4 K (auxDef_13604 (m + 1))) y (aux_sym_1303 k) := by
    rw [hy, aux_sym_3628.eq_of_ring_hom_lem_69]
    have := eq_of_ring_hom_lem_167 v e (Int.castRingHom (WittVector p (AuxStruct4 K (auxDef_13604 (m + 1))))) (sig v e z) k
    rw [aux_eq_lem_856] at this
    exact this.symm
  rw [aux_decl_342] at h4
  rwa [h4, sub_self, sub_zero] at h3

theorem sum_eq_lem_513 (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) :
    ev K _ (fun k => aux_sym_3790 p (auxDef_13604 (m + 1)) K (aux_sym_1303 k)) P = ∑ I ∈ (aux_sym_1175 p _ K P).support,
      aux_sym_10603 K m v (ev K _ (aux_sym_3591 p K m v e) (D p K I P)) * ev K _ (aux_sym_36 p K m v e) (monomial I 1) := by
  have : (fun k => aux_sym_3790 p (auxDef_13604 (m + 1)) K (aux_sym_1303 k)) = aux_decl_342 v e (aux_sym_3790 p (auxDef_13604 (m + 1)) K) + aux_sym_36 p K m v e := by
    funext k; simp [aux_sym_36]
  rw [this, aux_decl_174 _ _ P subset_rfl]
  simp only [aux_eq_lem_13721]

theorem aux_mem_lem_345 {P : AuxStruct4 K (auxDef_2553 2 (m + 1))} {δ : ℝ} (hδ : P ∈ submoduleDef_45 p _ K 1 δ) (I : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    aux_sym_10603 K m v (ev K _ (aux_sym_3591 p K m v e) (D p K I P)) * ev K _ (aux_sym_36 p K m v e) (monomial I 1) ∈
      submoduleDef_45 p (auxDef_13604 (m + 1)) K 1 ((e + 1) * δ) := by
  classical
  have h1 := aux_mem_lem_1242 (aux_le_lem_5504 m) (finset_lem_24 v e) (aux_mem_lem_2196 I hδ)
  have hI : (monomial I 1 : AuxStruct4 K (auxDef_2553 2 (m + 1))) ∈ submoduleDef_45 p _ K 1 (aux_sym_377 p 1 I) :=
    aux_sym_6919.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  have h2 := aux_mem_lem_1242 (aux_le_lem_5504 m) (finset_lem_5 v e) hI
  rw [aux_eq_lem_13721]
  convert aux_sym_3570 h1 h2 using 2
  push_cast; ring

theorem aux_mem_lem_547 (z : Fin 3 → ℤ) {θ : ℝ} {I : aux_sym_87 (auxDef_2553 2 (m + 1))} (hI : θ < aux_sym_377 p 1 I) :
    ev K _ (aux_sym_36 p K m v e) (monomial I 1) ∈ submoduleComapDef _ K (wittDef_21 p K (sig v e z)) (aux_sym_5845 aux_sym_62) θ :=
  aux_mem_lem_2193 (aux_mem_lem_1066 (aux_le_lem_5504 m) (aux_lem_1201 v e z) I) hI

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270
