import Proofs.Matrix.MatrixLocalRingSubring
import Proofs.Matrix.MatrixIdealLocalRingDefs
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.aux_sym_10
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R] {Λ : AuxStruct24 l} {A : Subring R} {Ψ h_step_17131 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : aux_sym_5046 n R}

open IsLocalRing
variable {s : List (Fin n)} {a b y z : aux_sym_3583 n R}
theorem aux_sym_7334 (s : List (Fin n)) : F H s (0 : aux_sym_3583 n R) = 1 := by simp [F, aux_eq_lem_213]
theorem aux_lem_12256 {S : Set (Fin l → ℤ)} {k : ℕ} {v} (h : v ∉ aux_sym_326 S ν k) : v ∉ aux_sym_326 S ν (k + 1) := fun c => h ⟨c.1, by have := c.2; omega⟩
theorem aux_eq_lem_10992 (p : Fin n → Bool) (h : ∀ i ∈ s, p i = false → a i = 0) : F H (s.filter p) a = F H s a := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have := ih fun j q => h j (List.mem_cons_of_mem _ q)
    simp only [F] at this ⊢
    cases e : p i
    · rw [List.filter_cons_of_neg (by simp [e]), this, List.map_cons, List.prod_cons, h i List.mem_cons_self e, aux_eq_lem_213, one_mul]
    · rw [List.filter_cons_of_pos e, List.map_cons, List.prod_cons, this, List.map_cons, List.prod_cons]
theorem aux_eq_lem_15807 {R' : Type} [CommRing R'] (φ : R →+* R') (h : IsUnit (2 : R)) (s) (a : aux_sym_3583 n R) :
    φ.mapMatrix (F H s a) = F H s fun i => φ (a i) := by
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => aux_sym_1708 _ h i _)
variable (A) in
structure aux_sym_4509 (ρ : R → R) : Prop where
  sub : ∀ z, ρ z - z ∈ A
  eq : ∀ z z', z - z' ∈ A → ρ z = ρ z'
  zero : ρ 0 = 0
theorem aux_decl_349 (A : Subring R) : ∃ ρ, aux_sym_4509 A ρ := by
  let o : R → R := fun z => (QuotientAddGroup.mk z : R ⧸ A.toAddSubgroup).out
  have h : ∀ z, o z - z ∈ A := fun z => (QuotientAddGroup.eq_iff_sub_mem (N := A.toAddSubgroup)).1 (QuotientAddGroup.out_eq' _)
  refine ⟨fun z => o z - o 0, fun z => ?_, fun z z' e => ?_, sub_self _⟩
  · convert sub_mem (h z) (h 0) using 1; ring
  · simp only [o, (QuotientAddGroup.eq_iff_sub_mem (N := A.toAddSubgroup)).2 e]
section
variable (γ : AuxStruct77 H R) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ aux_sym_326 Λ ν 0)
include γ nd hs
theorem aux_sym_158 (hy : ∀ i, i ∉ s → y i = 0) (h_step_18726 : ∀ i, i ∉ s → z i = 0) (e : F H s (a + y) = F H s a * F H s z) (k : ℕ)
    (hz : ∀ i, H.wt i ∉ aux_sym_326 Λ ν k → z i = 0) : ∀ i, H.wt i ∉ aux_sym_326 Λ ν (k + 1) → y i = z i := by
  have h1 := fun i => (hs i).1
  have aux_sym_10448 : ∀ y : aux_sym_3583 n R, (∀ i, i ∉ s → y i = 0) → (s.map fun i => y i • ad H.L R (Pi.single i 1)).sum = ad H.L R y := fun y b => by
    rw [← List.sum_toFinset _ nd, aux_eq_lem_13733]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ c => by rw [b i (mt List.mem_toFinset.2 c), zero_smul]
  have C : ∀ k, (∀ i, H.wt i ∉ aux_sym_326 Λ ν k → y i = 0) → (∀ i, H.wt i ∉ aux_sym_326 Λ ν k → z i = 0) → ∀ i, H.wt i ∉ aux_sym_326 Λ ν (k + 1) → y i = z i :=
    fun k p q i r => by
      have d1 := (γ.sum_mem_lem_25 (aux_mem_lem_19 Λ) h1 a p).2
      obtain ⟨d2, d3⟩ := γ.sum_mem_lem_25 (aux_mem_lem_19 Λ) h1 0 q
      rw [zero_add, aux_sym_7334] at d2 d3
      rw [aux_sym_10448 y hy, e] at d1
      rw [aux_sym_10448 z h_step_18726] at d3
      have aux_sym_5663 := aux_sym_5843 (aux_lem_5778 (aux_mem_lem_19 Λ) (γ.aux_eq_lem_978 (aux_mem_lem_19 Λ) h1 a).1.2 d2) (show k + 1 ≤ _ by omega)
      exact sub_eq_zero.1 (γ.aux_decl_429 (y := y - z) (by rw [aux_sym_6328]; convert sub_mem (add_mem aux_sym_5663 d3) d1 using 1; noncomm_ring) r)
  induction k with
  | zero => exact C 0 (fun i r => hy i (mt (hs i).1 r)) hz
  | succ k ih => exact C (k + 1) (fun i r => (ih (fun j t => hz j (aux_lem_12256 t)) i r).trans (hz i r)) hz
theorem aux_eq_zero_lem_1304 (h : ∀ i, i ∉ s → a i = 0) (hg : F H s a ∈ aux_sym_10408 H Λ ⊤ μ) (hi : H.wt i ⬝ᵥ μ ≤ 0) : a i = 0 := by
  have p := (γ.aux_eq_lem_978 (aux_mem_lem_19 Λ) (fun i => (hs i).1) a).1
  have hS : ∀ v ∈ aux_sym_326 Λ μ 0, ∀ w ∈ aux_sym_326 Λ μ 0, v + w ∈ aux_sym_326 Λ μ 0 := fun v c w d =>
    ⟨add_mem c.1 d.1, by have := c.2; have := d.2; rw [add_dotProduct]; omega⟩
  have m : ∀ j, j ∈ s.filter (fun j => 0 < H.wt j ⬝ᵥ μ) ↔ j ∈ s ∧ 0 < H.wt j ⬝ᵥ μ := by simp
  obtain ⟨b, ⟨aux_sym_8407, aux_sym_6691⟩, -⟩ := γ.aux_sym_110 (ν := ν) (g := F H s a) hS (nd.filter fun j => 0 < H.wt j ⬝ᵥ μ) (fun j => by
    rw [m, hs]; exact ⟨fun c => ⟨⟨c.1.1, c.2⟩, c.1.2⟩, fun c => ⟨⟨c.1.1, c.2⟩, c.1.2⟩⟩) ⟨p.1, fun c d f =>
      (em (H.wt c - H.wt d ∈ aux_sym_326 Λ μ 0)).elim (fun r => p.2 c d fun t => f ⟨r, t.2⟩) (((aux_sym_4018 γ).1 hg).2 c d)⟩
  rw [aux_eq_lem_10992 _ fun j _ c => aux_sym_8407 j fun d => by simp [((m j).1 d).2] at c] at aux_sym_6691
  rw [(γ.aux_sym_110 (aux_mem_lem_19 Λ) nd hs p).unique ⟨h, rfl⟩ ⟨fun j c => aux_sym_8407 j fun d => c ((m j).1 d).1, aux_sym_6691⟩]
  exact aux_sym_8407 i fun d => hi.not_gt ((m i).1 d).2
variable {ρ : R → R} (σ : aux_sym_4509 A ρ)
include σ
theorem aux_lem_8783 (hg : g ∈ aux_sym_10408 H Λ ⊤ ν) : ∃ a : aux_sym_3583 n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, ρ (a i) = a i) ∧ ∃ v ∈ aux_sym_10408 H Λ A ν, F H s a = g * v := by
  have h1 := fun i => (hs i).1
  have : ∀ k, ∃ a : aux_sym_3583 n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, H.wt i ∉ aux_sym_326 Λ ν k → ρ (a i) = a i) ∧ ∃ v ∈ aux_sym_10408 H Λ A ν, F H s a = g * v := fun k => by
    induction k with
    | zero =>
      obtain ⟨a, ⟨a1, a2⟩, -⟩ := γ.aux_sym_110 (aux_mem_lem_19 Λ) nd hs ((aux_sym_4018 γ).1 hg)
      exact ⟨a, a1, fun i r => by rw [a1 i (mt (h1 i) r), σ.zero], 1, one_mem _, by rw [a2, mul_one]⟩
    | succ k ih =>
      obtain ⟨a, a1, a2, v, v1, v2⟩ := ih
      obtain ⟨b, ⟨aux_sym_8407, aux_sym_6691⟩, -⟩ := γ.aux_sym_110 (aux_mem_lem_19 Λ) nd hs (mul_mem (γ.aux_eq_lem_978 (aux_mem_lem_19 Λ) h1 a).1 (γ.aux_eq_lem_978 (aux_mem_lem_19 Λ) h1 fun i => ρ (a i) - a i).1)
      have := aux_sym_158 γ nd hs (a := a) (y := b - a) (z := fun i => ρ (a i) - a i) (fun i r => by simp [a1 i r, aux_sym_8407 i r])
        (fun i r => by simp [a1 i r, σ.zero]) (by rw [add_sub_cancel, aux_sym_6691]) k fun i r => sub_eq_zero.2 (a2 i r)
      refine ⟨b, aux_sym_8407, fun i r => ?_, _, mul_mem v1 (aux_mem_lem_742 (s := s) (a := fun i => ρ (a i) - a i) fun i r =>
        aux_mem_lem_2095 (h1 i r).1 (h1 i r).2 (σ.sub _)), by rw [← aux_sym_6691, v2, mul_assoc]⟩
      rw [show b i = ρ (a i) from sub_left_inj.1 (this i r)]
      exact σ.eq _ _ (σ.sub _)
  obtain ⟨k, hk⟩ := Finite.exists_le fun i => (H.wt i ⬝ᵥ ν).toNat
  obtain ⟨a, a1, a2, r⟩ := this k
  exact ⟨a, a1, fun i => a2 i fun c => by have := c.2; have := hk i; omega, r⟩
theorem aux_eq_lem_13072 (γ' : AuxStruct77 H A) (a1 : ∀ i, i ∉ s → a i = 0) (aux_sym_8407 : ∀ i, i ∉ s → b i = 0) (a2 : ∀ i, ρ (a i) = a i) (aux_sym_6691 : ∀ i, ρ (b i) = b i)
    (h : aux_sym_491 H Λ A (F H s b) (F H s a)) : b = a := by
  have h1 := fun i => (hs i).1
  obtain ⟨v, v1, e⟩ := h
  obtain ⟨-, u, u1, aux_sym_8753⟩ := γ.aux_eq_lem_978 (aux_mem_lem_19 Λ) h1 a
  have p := mul_mem u1 (γ.aux_eq_lem_978 (aux_mem_lem_19 Λ) h1 b).1
  rw [e, ← mul_assoc, aux_sym_8753, one_mul] at p
  obtain ⟨z, aux_sym_7014, aux_sym_619, rfl⟩ := aux_eq_zero_lem_1376 γ' nd hs (aux_mem_lem_2619 γ γ' ((aux_sym_4018 γ).2 p) (aux_mem_lem_2079 γ'.two v1))
  have : ∀ k i, H.wt i ∉ aux_sym_326 Λ ν k → z i = 0 := fun k => by
    induction k with
    | zero => exact fun i r => aux_sym_619 i (mt (h1 i) r)
    | succ k ih =>
      intro i r
      have q := aux_sym_158 γ nd hs (a := a) (y := b - a) (fun i r => by simp [a1 i r, aux_sym_8407 i r]) aux_sym_619 (by rw [add_sub_cancel, e]) k ih i r
      rw [← q, Pi.sub_apply, ← a2, ← aux_sym_6691, σ.eq (b i) (a i) (by rw [← Pi.sub_apply, q]; exact aux_sym_7014 i), sub_self]
  rw [show z = 0 from funext fun i => this (H.wt i ⬝ᵥ ν).toNat i fun c => by have := c.2; omega, aux_sym_7334, mul_one] at e
  exact (γ.aux_sym_110 (aux_mem_lem_19 Λ) nd hs (γ.aux_eq_lem_978 (aux_mem_lem_19 Λ) h1 b).1).unique ⟨aux_sym_8407, rfl⟩ ⟨a1, e⟩
end
theorem aux_sym_10292 (γ : AuxStruct77 H R) (ν) (hg : g ∈ aux_sym_10408 H Λ ⊤ μ) : ∃ u ∈ U H ⊤ {v | v ∈ aux_sym_326 Λ μ 0 ∧ 0 < v ⬝ᵥ ν},
    ∃ u' ∈ U H ⊤ {v | v ∈ aux_sym_326 Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0}, g = u * u' := by
  obtain ⟨s, nd, -, hs⟩ := aux_sym_6499 (H := H) {v | v ∈ aux_sym_326 Λ μ 0 ∧ 0 < v ⬝ᵥ ν}
  obtain ⟨s', aux_sym_3183, -, hs'⟩ := aux_sym_6499 (H := H) {v | v ∈ aux_sym_326 Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0}
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.aux_sym_110 (aux_mem_lem_19 Λ) (nd.append aux_sym_3183 fun i p q => ((hs i).1 p).2.not_ge ((hs' i).1 q).2) (fun i => by
    rw [List.mem_append, hs, hs']
    exact ⟨fun c => c.elim And.left And.left, fun c => (lt_or_ge 0 _).imp (And.intro c) (And.intro c)⟩) ((aux_sym_4018 γ).1 hg)
  exact ⟨F H s a, aux_mem_lem_742 fun i p => aux_mem_lem_1901 (aux_ne_zero_lem_181 ((hs i).1 p).1) ((hs i).1 p) trivial, F H s' a,
    aux_mem_lem_742 fun i p => aux_mem_lem_1901 (aux_ne_zero_lem_181 ((hs' i).1 p).1) ((hs' i).1 p) trivial, by simp [F]⟩
theorem refine (σ : Std H) (ν : Fin l → ℤ) : ∃ μ, aux_sym_7723 H Λ μ ∧ ∀ i, 0 < H.wt i ⬝ᵥ μ → 0 ≤ H.wt i ⬝ᵥ ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => |H.wt i ⬝ᵥ 1|
  have k : ∀ i, H.wt i ⬝ᵥ ν < 0 → H.wt i ⬝ᵥ ((M + 1) • ν + 1) < 0 := fun i h => by
    have := abs_le.1 (hM i)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith
  refine ⟨(M + 1) • ν + 1, fun i p q e => ?_, fun i h => not_lt.1 fun c => (k i c).not_gt h⟩
  obtain ⟨j, f⟩ := aux_sym_2786 σ i
  have aux_sym_5336 := k i
  have aux_sym_5555 := k j
  rw [aux_eq_lem_16109 f, aux_eq_lem_16109 f] at aux_sym_5555
  have z : H.wt i ⬝ᵥ ν = 0 := by omega
  rw [dotProduct_add, dotProduct_smul, z, smul_zero, zero_add] at e
  exact aux_sym_6287 σ i p q e
variable (ν) in
def aux_sym_10149 : AddSubmonoid (Fin l → ℤ) := ⟨⟨{v | v ⬝ᵥ ν ≤ 0}, fun {a b} p q => by
  show (a + b) ⬝ᵥ ν ≤ 0; rw [add_dotProduct]; exact add_nonpos p q⟩, (zero_dotProduct ν).le⟩
theorem aux_mem_lem_2209 {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : g ∈ U H A Ψ) : φ.mapMatrix g ∈ U H ⊤ Ψ :=
  aux_lem_13099 (P := fun g => φ.mapMatrix g ∈ U H ⊤ Ψ) (by rw [map_one]; exact one_mem _) (fun i p q a _ => by
    rw [aux_sym_1708 _ h2]; exact aux_mem_lem_1901 p q trivial) (fun _ _ p q => by rw [map_mul]; exact mul_mem p q) h
theorem mem_of_ring_hom_lem_4 {R' : Type} [CommRing R'] (φ : R →+* R') (h : g ∈ AuxStruct242 H R Ψ) : φ.mapMatrix g ∈ AuxStruct242 H R' Ψ := fun a b f => by
  rw [RingHom.mapMatrix_apply, map_apply, h a b f, map_zero]
section
variable [IsLocalRing R] (γ : AuxNs1249 H R)
variable (H R Λ ν) in
def aux_sym_7730 : Submonoid (aux_sym_5046 n R) where
  carrier := {y | y ∈ G H Λ ⊤ ∧ (residue R).mapMatrix y ∈ AuxStruct242 H _ (aux_sym_10149 ν)}
  one_mem' := ⟨one_mem _, mem_of_ring_hom_lem_4 _ (aux_mem_lem_1043 (zero_mem _) _)⟩
  mul_mem' := fun p q => ⟨mul_mem p.1 q.1, by rw [map_mul]; exact aux_mem_lem_1909 p.2 q.2 fun _ c _ d => add_mem c d⟩
include γ
theorem AuxNs1249.aux_mem_lem_1484 (h : g ∈ U H ⊤ Ψ) (k : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0) : g ∈ aux_sym_7730 H R Λ ν :=
  ⟨aux_le_lem_6528 (aux_lem_11908 h fun i p q => (k i p q).1), mem_of_ring_hom_lem_4 _ (γ.toAuxStruct77.aux_le_lem_4187 (C := aux_sym_10149 ν) (fun i p q => (k i p q).2) h).2⟩
theorem AuxNs1249.aux_eq_lem_3089 (aux_sym_7269 : subringDef_10 H R Λ) (h : g ∈ aux_sym_7730 H R Λ ν) : ∃ v ∈ aux_sym_10408 H Λ ⊤ ν, (residue R).mapMatrix v = 1 ∧
    ∃ m ∈ G H (aux_sym_1389 Λ (-ν)) ⊤, ∃ v' ∈ aux_sym_10408 H Λ ⊤ (-ν), g = v * m * v' := by
  obtain ⟨g', -, e⟩ := aux_lem_3476 γ.toAuxStruct77 h.1
  obtain ⟨v, v1, v', v2, m, m1, rfl⟩ := aux_sym_7269 (-ν) g h.1 (aux_sym_10551 e fun a b f => (residue_eq_zero_iff _).1
    (h.2 a b fun c => by have c : (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0 := c; rw [dotProduct_neg] at f; omega))
  rw [neg_neg] at v1
  refine ⟨v, v1, ?_, m, m1, v', v2, rfl⟩
  obtain ⟨u, u1, aux_sym_8753⟩ := aux_lem_11867 γ.toAuxStruct77 v2
  obtain ⟨m', p1, p2⟩ := aux_lem_3476 γ.toAuxStruct77 m1
  have := mul_mem (mul_mem h (γ.aux_mem_lem_1484 u1 fun i _ q => ⟨q.1, by have := q.2; rw [dotProduct_neg] at this; omega⟩))
    (show m' ∈ aux_sym_7730 H R Λ ν from ⟨aux_lem_12449 inf_le_left p1, mem_of_ring_hom_lem_4 _ (aux_sym_449 (aux_mem_lem_1235 p1) fun v c =>
      (neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (aux_iff_lem_1787.1 c).2)).le)⟩)
  rw [mul_assoc _ v', aux_sym_8753, mul_one, mul_assoc, p2, mul_one] at this
  have o : (1 : aux_sym_5046 n (ResidueField R)) ∈ AuxStruct242 H _ (aux_sym_10149 ν) := aux_mem_lem_1043 (zero_mem (aux_sym_10149 ν)) _
  exact sub_eq_zero.1 (aux_sym_9410 ((aux_sym_4018 (Λ := Λ) (ν := ν) (γ.map (residue R)).toAuxStruct77).1 (aux_mem_lem_2209 _ γ.two v1)).2 (sub_mem this.2 o)
    fun v c d => c.2.not_ge d)
theorem AuxNs1249.aux_decl_164 {ι : Type} {r : ι → aux_sym_5046 n R} (r1 : ∀ f, r f ∈ aux_sym_3053 H Λ ⊤) (r2 : ∀ g ∈ aux_sym_3053 H Λ ⊤, ∃ f, ∃ t ∈ T H ⊤, g = r f * t) (ν)
    (hg : g ∈ G H Λ ⊤) : ∃ μ, ∃ u ∈ U H ⊤ {v | v ∈ aux_sym_326 Λ μ 0 ∧ 0 < v ⬝ᵥ ν}, ∃ y ∈ aux_sym_7730 H R Λ ν,
      g = u * y ∨ ∃ f i, H.wt i ∈ aux_sym_326 Λ ν 0 ∧ H.wt i ⬝ᵥ μ ≤ 0 ∧ g = r f * (u * y) := by
  have σ := γ.aux_sym_8325
  obtain ⟨μ, m1, aux_sym_1112⟩ := refine (Λ := Λ) σ ν
  have lo : ∀ {μ} {u : aux_sym_5046 n R}, u ∈ U H ⊤ {v | v ∈ aux_sym_326 Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0} → u ∈ aux_sym_7730 H R Λ ν := fun h => γ.aux_mem_lem_1484 h fun _ _ q => ⟨q.1.1, q.2⟩
  obtain ⟨u, a1, s, a2, y, a3, rfl⟩ := γ.aux_eq_lem_8754 m1 m1.aux_sym_191 (J := {y | y ∈ aux_sym_7730 H R Λ ν}) (one_mem (aux_sym_7730 H R Λ ν)) (fun i a p q c y hy =>
    mul_mem (show x H i a ∈ aux_sym_7730 H R Λ ν from c.elim (fun c => γ.aux_mem_lem_1484 (aux_mem_lem_1901 (Ψ := {H.wt i}) p rfl trivial) fun j _ e => by
        obtain ⟨k, f⟩ := aux_sym_2786 σ i
        have := aux_sym_1112 k
        rw [aux_eq_lem_16109 f, aux_eq_lem_16109 f, ← dotProduct_neg] at this
        rw [show H.wt j = H.wt i from e]
        exact ⟨q, by omega⟩)
      fun c => ⟨aux_mem_lem_2281 p q trivial, by
        rw [aux_sym_1708 _ γ.two, (residue_eq_zero_iff _).2 c, aux_eq_lem_213]; exact aux_mem_lem_1043 (zero_mem _) _⟩) hy) hg
  obtain ⟨f, t, t1, rfl⟩ := r2 s a2
  have aux_sym_6438 : t * y ∈ aux_sym_7730 H R Λ ν := mul_mem ⟨aux_lem_7219 t1, mem_of_ring_hom_lem_4 _ (aux_sym_5015 (aux_sym_10149 ν) t1).2⟩ a3
  obtain ⟨c1, w, c2, ω, aux_sym_10146, aux_sym_10046⟩ := r1 f
  obtain ⟨μ', d1⟩ := aux_decl_343 w.symm μ
  by_cases h : ∃ i, H.wt i ∈ aux_sym_326 Λ ν 0 ∧ H.wt i ⬝ᵥ μ' ≤ 0
  · obtain ⟨i, h1, h2⟩ := h
    obtain ⟨u1, aux_sym_8407, aux_sym_6691⟩ : ∃ y ∈ aux_sym_10408 H Λ ⊤ μ', u * r f = r f * y :=
      aux_lem_13099 (P := fun u => ∃ y ∈ aux_sym_10408 H Λ ⊤ μ', u * r f = r f * y) ⟨1, one_mem _, by simp⟩ (fun i p q a _ =>
        let ⟨_, _, e1, _, aux_sym_7858, aux_sym_755⟩ := c2.pass γ.toAuxStruct77 c1 p q.1
        ⟨_, aux_mem_lem_2095 (A := ⊤) aux_sym_7858 (by rw [e1, d1]; exact q.2) trivial, aux_sym_755 a⟩) (fun a b ⟨y, aux_sym_2778, y2⟩ ⟨z, aux_sym_7014, aux_sym_619⟩ =>
          ⟨y * z, mul_mem aux_sym_2778 aux_sym_7014, by rw [mul_assoc, aux_sym_619, ← mul_assoc, y2, mul_assoc]⟩) a1
    obtain ⟨v, v1, v', v2, rfl⟩ := aux_sym_10292 γ.toAuxStruct77 ν aux_sym_8407
    exact ⟨μ', v, v1, _, mul_mem (lo v2) aux_sym_6438, Or.inr ⟨f, i, h1, h2, by rw [← mul_assoc u, aux_sym_6691]; simp only [mul_assoc]⟩⟩
  obtain ⟨ν', d2⟩ := aux_decl_343 w.symm ν
  have d3 : ∀ v, w v ⬝ᵥ ν = v ⬝ᵥ ν' := fun v => by rw [← d2, w.symm_apply_apply]
  have aux_sym_5336 : ∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν → 0 ≤ H.wt i ⬝ᵥ ν' := fun i p q => by
    obtain ⟨j, e, -⟩ := c2.ex γ.toAuxStruct77 c1 i
    rw [← d3, ← e]
    exact aux_sym_1112 j (by rw [e, ← d1, w.symm_apply_apply]; exact not_le.1 fun c => h ⟨i, ⟨p, q⟩, c⟩)
  obtain ⟨τ, e1, e2⟩ := refine (Λ := Λ) σ (ν + ν')
  have aux_sym_5555 : ∀ v, AuxNs11 H τ Λ v → 0 ≤ v ⬝ᵥ ν' ∧ 0 ≤ v ⬝ᵥ ν := by
    rintro _ ⟨⟨i, rfl⟩, p, q⟩
    obtain ⟨j, e⟩ := aux_sym_2786 σ i
    have aux_sym_1323 := e2 i q
    have aux_sym_1492 := aux_sym_5336 i p
    have aux_sym_4257 := aux_sym_5336 j (aux_mem_lem_1490 e p)
    rw [aux_eq_lem_16109 e, aux_eq_lem_16109 e] at aux_sym_4257
    rw [dotProduct_add] at aux_sym_1323
    omega
  obtain rfl := σ.aux_eq_lem_7244 e1 (fun v p => (aux_sym_5555 v p).1) (fun v p => (aux_sym_5555 v p).2) aux_sym_10146 fun v => aux_sym_10046 v ▸ d3 v
  obtain ⟨v, v1, v', v2, rfl⟩ := aux_sym_10292 γ.toAuxStruct77 ν a1
  exact ⟨μ, v, v1, _, mul_mem (lo v2) (mul_mem ⟨c1, mem_of_ring_hom_lem_4 _ fun a b c => c2 a b fun e => c (show (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0 by
    rw [sub_dotProduct, e, d3, sub_self])⟩ aux_sym_6438), Or.inl (by simp only [mul_assoc])⟩
end

end aux_sym_6671.aux_sym_5566.aux_sym_10
