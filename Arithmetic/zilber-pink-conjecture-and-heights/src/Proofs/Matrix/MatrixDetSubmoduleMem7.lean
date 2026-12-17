import Proofs.Matrix.MatrixDetTraceEq41
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
variable {S : Set (Fin l → ℤ)} {ν : Fin l → ℤ} {j k : ℕ} {M M' g : aux_sym_5046 n R}

variable (H) in
def F (s : List (Fin n)) (a : aux_sym_3583 n R) : aux_sym_5046 n R := (s.map fun i => x H i (a i)).prod
theorem aux_sym_5843 (h : M ∈ AuxStruct242 H R (aux_sym_326 S ν k)) (e : j ≤ k) : M ∈ AuxStruct242 H R (aux_sym_326 S ν j) :=
  aux_sym_449 h fun _ a => ⟨a.1, (Int.ofNat_le.2 e).trans_lt a.2⟩
theorem aux_ne_zero_lem_181 {v} (h : v ∈ aux_sym_326 S ν k) : v ≠ 0 := fun e => by have := h.2; rw [e, zero_dotProduct] at this; omega
theorem aux_eq_zero_lem_1022 (h : ∀ k, M ∈ AuxStruct242 H R (aux_sym_326 S ν k)) : M = 0 := Matrix.ext fun i j =>
  h ((H.wt i - H.wt j) ⬝ᵥ ν).toNat i j fun a => a.2.not_ge (Int.self_le_toNat _)
theorem aux_lem_25729 : aux_sym_10576 H.L (1 : aux_sym_5046 n R) := fun y => by simp
section
variable (hS : ∀ v ∈ S, ∀ w ∈ S, v + w ∈ S)
include hS
theorem aux_lem_5778 (h : M ∈ AuxStruct242 H R (aux_sym_326 S ν j)) (h' : M' ∈ AuxStruct242 H R (aux_sym_326 S ν k)) : M * M' ∈ AuxStruct242 H R (aux_sym_326 S ν (j + k + 1)) :=
  aux_mem_lem_1909 h h' fun v a w b => ⟨hS v a.1 w b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩
variable (H R ν) in
def AuxNs882 : Submonoid (aux_sym_5046 n R) where
  carrier := {g | aux_sym_10576 H.L g ∧ g - 1 ∈ AuxStruct242 H R (aux_sym_326 S ν 0)}
  one_mem' := ⟨aux_lem_25729, by simp⟩
  mul_mem' := fun {a b} x y => ⟨x.1.mul y.1, by
    rw [show a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) by noncomm_ring]
    exact add_mem (add_mem (aux_sym_5843 (aux_lem_5778 hS x.2 y.2) (by omega)) x.2) y.2⟩
theorem AuxStruct77.aux_sym_4020 (γ : AuxStruct77 H R) {i} (h : H.wt i ∈ aux_sym_326 S ν 0) (a : R) : x H i a ∈ AuxNs882 H R ν hS := ⟨γ.aux_lem_11690 (aux_ne_zero_lem_181 h) a, by
  rw [x, add_assoc, add_sub_cancel_left, pow_two (ad H.L R (Pi.single i 1))]
  exact add_mem (Submodule.smul_mem _ _ (aux_mem_lem_2560 h)) (Submodule.smul_mem _ _ (aux_sym_5843 (aux_lem_5778 hS (aux_mem_lem_2560 h) (aux_mem_lem_2560 h)) (by omega)))⟩
variable (γ : AuxStruct77 H R) {s : List (Fin n)}
include γ
theorem AuxStruct77.aux_eq_lem_978 (h : ∀ i ∈ s, H.wt i ∈ aux_sym_326 S ν 0) (a : aux_sym_3583 n R) :
    F H s a ∈ AuxNs882 H R ν hS ∧ ∃ g ∈ AuxNs882 H R ν hS, g * F H s a = 1 := by
  induction s with
  | nil => exact ⟨one_mem _, 1, one_mem _, one_mul _⟩
  | cons i s ih =>
    obtain ⟨h1, g, h2, h3⟩ := ih fun j b => h j (List.mem_cons_of_mem _ b)
    have hi := h i List.mem_cons_self
    refine ⟨mul_mem (γ.aux_sym_4020 hS hi _) h1, _, mul_mem h2 (γ.aux_sym_4020 hS hi (-a i)), ?_⟩
    show _ * (x H i (a i) * F H s a) = 1
    rw [mul_assoc, ← mul_assoc (x H i _), γ.aux_sym_9418 (aux_ne_zero_lem_181 hi), neg_add_cancel, aux_eq_lem_213, one_mul, h3]
theorem AuxStruct77.sum_mem_lem_25 (h : ∀ i ∈ s, H.wt i ∈ aux_sym_326 S ν 0) (a : aux_sym_3583 n R) {y : aux_sym_3583 n R} (hy : ∀ i, H.wt i ∉ aux_sym_326 S ν k → y i = 0) :
    F H s (a + y) - F H s a ∈ AuxStruct242 H R (aux_sym_326 S ν k) ∧
      F H s (a + y) - F H s a - (s.map fun i => y i • ad H.L R (Pi.single i 1)).sum ∈ AuxStruct242 H R (aux_sym_326 S ν (k + 1)) := by
  induction s with
  | nil => simp [F]
  | cons i s ih =>
    have hs := fun j b => h j (List.mem_cons_of_mem _ b)
    obtain ⟨h1, h2⟩ := ih hs
    have hi := h i List.mem_cons_self
    obtain ⟨h3, h4⟩ : y i • ad H.L R (Pi.single i 1) ∈ AuxStruct242 H R (aux_sym_326 S ν k) ∧
        x H i (a i + y i) - x H i (a i) - y i • ad H.L R (Pi.single i 1) ∈ AuxStruct242 H R (aux_sym_326 S ν (k + 1)) := by
      by_cases b : H.wt i ∈ aux_sym_326 S ν k
      · refine ⟨Submodule.smul_mem _ _ (aux_mem_lem_2560 b), ?_⟩
        rw [show x H i (a i + y i) - x H i (a i) - y i • ad H.L R (Pi.single i 1) =
          (Ring.inverse 2 * ((a i + y i) ^ 2 - a i ^ 2)) • (ad H.L R (Pi.single i 1) * ad H.L R (Pi.single i 1)) by
            rw [x, x, pow_two (ad H.L R (Pi.single i 1))]; generalize ad H.L R (Pi.single i 1) * ad H.L R (Pi.single i 1) = Q; generalize ad H.L R (Pi.single i 1) = P; module]
        exact Submodule.smul_mem _ _ (aux_sym_5843 (aux_lem_5778 hS (aux_mem_lem_2560 b) (aux_mem_lem_2560 hi)) (by omega))
      · simp [hy i b]
    have h5 := add_mem (aux_sym_5843 h4 k.le_succ) h3
    rw [sub_add_cancel] at h5
    have aux_sym_10106 := add_mem (aux_lem_5778 hS h5 (γ.aux_eq_lem_978 hS hs (a + y)).1.2) (aux_sym_5843 (aux_lem_5778 hS (γ.aux_sym_4020 hS hi (a i)).2 h1) (show k + 0 + 1 ≤ _ by omega))
    simp only [F, List.map_cons, List.prod_cons, List.sum_cons, Pi.add_apply] at *
    exact ⟨by convert add_mem (add_mem (aux_sym_5843 aux_sym_10106 (by omega)) h5) h1 using 1; noncomm_ring,
      by convert add_mem (add_mem (aux_sym_5843 aux_sym_10106 (by omega)) h4) h2 using 1; noncomm_ring⟩
theorem AuxStruct77.aux_sym_110 (nd : s.Nodup) (h : ∀ i, i ∈ s ↔ H.wt i ∈ aux_sym_326 S ν 0) (hg : g ∈ AuxNs882 H R ν hS) :
    ∃! a : aux_sym_3583 n R, (∀ i, i ∉ s → a i = 0) ∧ g = F H s a := by
  have h1 := fun i => (h i).1
  have aux_sym_10448 : ∀ y : aux_sym_3583 n R, (∀ i, i ∉ s → y i = 0) → (s.map fun i => y i • ad H.L R (Pi.single i 1)).sum = ad H.L R y := fun y b => by
    rw [← List.sum_toFinset _ nd, aux_eq_lem_13733]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ c => by rw [b i (mt List.mem_toFinset.2 c), zero_smul]
  refine existsUnique_of_exists_of_unique ?_ fun a b ⟨a1, a2⟩ ⟨aux_sym_8407, aux_sym_6691⟩ => ?_
  · have : ∀ k, ∃ a : aux_sym_3583 n R, (∀ i, i ∉ s → a i = 0) ∧ g - F H s a ∈ AuxStruct242 H R (aux_sym_326 S ν k) := fun k => by
      induction k with
      | zero => exact ⟨0, fun _ _ => rfl, sub_sub_sub_cancel_right g _ 1 ▸ sub_mem hg.2 (γ.aux_eq_lem_978 hS h1 0).1.2⟩
      | succ k ih =>
        obtain ⟨a, a1, a2⟩ := ih
        obtain ⟨-, u, u1, aux_sym_8753⟩ := γ.aux_eq_lem_978 hS h1 a
        have aux_sym_10939 := aux_sym_5843 (aux_lem_5778 hS u1.2 a2) (show k + 1 ≤ _ by omega)
        obtain ⟨y, aux_sym_2778, y2⟩ := aux_mem_lem_1545 γ (by
          rw [sub_mul, one_mul, sub_add_cancel, mul_sub, aux_sym_8753, add_sub_cancel]; exact u1.1.mul hg.1)
          (add_mem (aux_sym_5843 aux_sym_10939 k.le_succ) a2)
        have h_step_28263 : ∀ i, i ∉ s → y i = 0 := fun i b => γ.aux_decl_429 (aux_sym_5843 aux_sym_2778 k.zero_le) (mt (h i).2 b)
        refine ⟨a + y, fun i b => by simp [a1 i b, h_step_28263 i b], ?_⟩
        convert sub_mem (sub_mem y2 aux_sym_10939) (γ.sum_mem_lem_25 hS h1 a fun i => γ.aux_decl_429 aux_sym_2778).2 using 1
        rw [aux_sym_10448 y h_step_28263]; abel
    obtain ⟨a, a1, a2⟩ := this (Finset.univ.sup fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ν).toNat)
    exact ⟨a, a1, sub_eq_zero.1 (Matrix.ext fun i j => a2 i j fun c => c.2.not_ge ((Int.self_le_toNat _).trans
      (Int.ofNat_le.2 (Finset.le_sup (f := fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ν).toNat) (Finset.mem_univ (i, j))))))⟩
  · obtain ⟨y, rfl⟩ : ∃ y, b = a + y := ⟨b - a, by simp⟩
    have h_step_28263 : ∀ i, i ∉ s → y i = 0 := fun i c => by simpa [a1 i c] using aux_sym_8407 i c
    rw [γ.inj (y := y) (aux_eq_zero_lem_1022 (H := H) (S := S) (ν := ν) ?_), add_zero]
    intro k
    induction k with
    | zero => exact aux_sym_3170 fun i c => h_step_28263 i (mt (h i).1 c)
    | succ k ih =>
      have := (γ.sum_mem_lem_25 hS h1 a fun i => γ.aux_decl_429 ih).2
      rwa [← a2, ← aux_sym_6691, sub_self, zero_sub, aux_sym_10448 y h_step_28263, neg_mem_iff] at this
theorem AuxStruct77.aux_eq_lem_9305 : AuxNs882 H R ν hS = U H ⊤ (aux_sym_326 S ν 0) := by
  classical
  refine le_antisymm (fun g hg => ?_) (Submonoid.closure_le.2 (by rintro _ ⟨i, -, b, a, -, rfl⟩; exact γ.aux_sym_4020 hS b a))
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.aux_sym_110 hS (Finset.univ.filter fun i => H.wt i ∈ aux_sym_326 S ν 0).nodup_toList (by simp) hg
  refine list_prod_mem fun _ b => ?_
  obtain ⟨i, c, rfl⟩ := List.mem_map.1 b
  have d := (Finset.mem_filter.1 (Finset.mem_toList.1 c)).2
  exact Submonoid.subset_closure ⟨i, aux_ne_zero_lem_181 d, d, _, trivial, rfl⟩
end

theorem aux_sym_9398 {c : ℕ} (h : IsUnit (c.factorial : R)) {m : ℤ} (m0 : m ≠ 0) (hm : m.natAbs ≤ c) : IsUnit (m : R) :=
  isUnit_of_dvd_unit (by exact_mod_cast Int.cast_dvd_cast (α := R) _ _ (Int.natAbs_dvd.1
    (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 m0) hm)))) h
theorem det_eq_lem_81 : (aux_sym_9261 H.L R).det = ((aux_sym_9261 H.L ℤ).det : R) := by
  rw [Int.cast_det]; rfl
theorem Std.aux_sym_1573 (σ : Std H) {c : ℕ} (hc : (aux_sym_6671.aux_sym_9261 H.L ℤ).det.natAbs + 3 ≤ c) (h : IsUnit (c.factorial : R)) : AuxStruct77 H R :=
  ⟨by exact_mod_cast aux_sym_9398 h (m := 2) (by norm_num) (by omega), by exact_mod_cast aux_sym_9398 h (m := 3) (by norm_num) (by omega),
    det_eq_lem_81 (H := H) (R := R) ▸ aux_sym_9398 h (fun e => σ.aux_sym_9261 (by rw [det_eq_lem_81, e, Int.cast_zero])) (by omega), fun i hi => by
      have := congrArg (Int.castRingHom R).mapMatrix (σ.aux_sym_8728 i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from aux_sym_7816 i] at this
      rw [aux_sym_7816]; exact this⟩
theorem AuxNs149.aux_sym_303 {c : ℕ} {A : Subring R} (h : AuxNs149 c A) : IsUnit (c.factorial : A) :=
  let ⟨b, h1, h2⟩ := h; IsUnit.of_mul_eq_one_right ⟨b, h1⟩ (Subtype.ext (by simpa using h2))
theorem AuxNs149.unit' {c : ℕ} {A : Subring R} (h : AuxNs149 c A) : IsUnit (c.factorial : R) :=
  let ⟨b, _, h2⟩ := h; IsUnit.of_mul_eq_one_right b h2

section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem aux_sym_1708 (h : IsUnit (2 : R)) (i) (a : R) : φ.mapMatrix (x H i a) = x H i (φ a) := by
  have e : φ.mapMatrix (ad H.L R (Pi.single i 1)) = ad H.L R' (Pi.single i 1) := by rw [aux_sym_7816, aux_sym_7816]; ext; simp
  have s : ∀ (b : R) (M : aux_sym_5046 n R), φ.mapMatrix (b • M) = φ b • φ.mapMatrix M := fun b M => by ext; simp
  rw [x, x, map_add, map_add, map_one, s, s, map_pow, e, map_mul, map_pow, show φ (Ring.inverse 2) = Ring.inverse 2 from
    (Ring.eq_mul_inverse_iff_mul_eq _ 1 _ (map_ofNat φ 2 ▸ h.map φ)).2 (by
      rw [← map_ofNat φ 2, ← map_mul, Ring.inverse_mul_cancel _ h, map_one]) |>.trans (one_mul _)]
theorem aux_sym_10593 (ν) (u : Rˣ) : φ.mapMatrix (H.aux_sym_9569 ν u) = H.aux_sym_9569 ν (Units.map φ u) := by
  rw [RingHom.mapMatrix_apply, AuxNs4060.aux_sym_9569, diagonal_map (map_zero φ), AuxNs4060.aux_sym_9569]
  simp only [← map_zpow]; rfl
end
theorem subring_eq_lem_3 (A : Subring R) (h : IsUnit (2 : A)) (Ψ) : (U H (⊤ : Subring A) Ψ).map A.subtype.mapMatrix = U H A Ψ := by
  refine (MonoidHom.map_mclosure _ _).trans (congrArg _ (Set.ext fun g => ⟨?_, ?_⟩))
  · rintro ⟨_, ⟨i, a1, a2, a, -, rfl⟩, rfl⟩; exact ⟨i, a1, a2, a, a.2, aux_sym_1708 _ h i a⟩
  · rintro ⟨i, a1, a2, a, a3, rfl⟩; exact ⟨_, ⟨i, a1, a2, ⟨a, a3⟩, trivial, rfl⟩, aux_sym_1708 _ h i _⟩
theorem subring_eq_lem (A : Subring R) : (T H (⊤ : Subring A)).map A.subtype.mapMatrix = T H A := by
  refine (MonoidHom.map_mclosure _ _).trans (congrArg _ (Set.ext fun g => ⟨?_, ?_⟩))
  · rintro ⟨_, ⟨ν, u, -, -, rfl⟩, rfl⟩; exact ⟨ν, _, u.1.2, u⁻¹.1.2, aux_sym_10593 _ ν u⟩
  · rintro ⟨ν, u, a1, a2, rfl⟩
    exact ⟨_, ⟨ν, ⟨⟨_, a1⟩, ⟨_, a2⟩, Subtype.ext u.3, Subtype.ext u.4⟩, trivial, trivial, rfl⟩, aux_sym_10593 _ ν _⟩
theorem aux_eq_lem_7060 (A : Subring R) (h : IsUnit (2 : A)) (Λ) : (G H Λ (⊤ : Subring A)).map A.subtype.mapMatrix = G H Λ A := by
  rw [G, Submonoid.map_sup, subring_eq_lem, subring_eq_lem_3 A h, G]

theorem aux_lem_10831 : auxDef_6783 := fun n l H σ => ⟨_, Nat.succ_pos _, fun Λ R _ A ok ν s nd hs g hg => by
  have γ := σ.aux_sym_1573 le_rfl ok.aux_sym_303
  have γ' := σ.aux_sym_1573 le_rfl ok.unit'
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  obtain ⟨g, h0, rfl⟩ := (subring_eq_lem_3 A γ.two _).ge hg
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.aux_sym_110 hS nd hs ((γ.aux_eq_lem_9305 hS).ge h0)
  have e : A.subtype.mapMatrix (F H s a) = F H s fun i => (a i : R) := by
    rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => aux_sym_1708 _ γ.two i _)
  have a2 : ∀ i, i ∉ s → (a i : R) = 0 := fun i b => congrArg Subtype.val (a1 i b)
  exact ⟨_, ⟨fun i => (a i).2, a2, e⟩, fun b hb => (γ'.aux_sym_110 hS nd hs (γ'.aux_eq_lem_978 hS (fun i => (hs i).1) _).1).unique
    ⟨hb.2.1, e.symm.trans hb.2.2⟩ ⟨a2, rfl⟩⟩⟩

end aux_sym_6671.aux_sym_5566
