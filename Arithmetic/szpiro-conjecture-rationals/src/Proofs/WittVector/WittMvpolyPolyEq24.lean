module
public import Proofs.WittVector.WittMvpolyPoly4
public import Proofs.WittVector.WittMvpolyLinearMapEq
public import Proofs.WittVector.WittMvpolyFinrankLt
public import Proofs.WittVector.WittMvpolyRingHom7
public import Foundations.WittVector.WittMvpolyPoly2
public import Foundations.MvPolynomial.MvpolyPolyAlgHomEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207.WittMvpolyNs22
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_286 aux_sym_5167.V.AuxNs272
open aux_sym_5167.aux_sym_10678.Core (AuxNs400 AuxNs4661)
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) (κ : aux_sym_371 Φ B s)

theorem aux_lem_718 {R : Type} [CommRing R] (v w : Φ → R) (u : Bool → Rˣ) :
    κ.aux_sym_8097 𝓜 (v * w) u = κ.aux_sym_8097 𝓜 v u * κ.aux_sym_8097 𝓜 w 1 := by
  funext i
  rcases i with (_ | g) | (_ | i) | i <;> simp [aux_sym_371.aux_sym_8097] <;> ring

theorem aux_eq_lem_16485 {R : Type} [CommRing R] (l D : ℕ) (v w : Φ → R) (u : Bool → Rˣ) :
    κ.aux_sym_5421 𝓜 l D (v * w) u = κ.aux_sym_5421 𝓜 l D v u * κ.aux_sym_5421 𝓜 l D w 1 := by
  simp [aux_sym_371.aux_sym_5421]
  ring

theorem aux_eq_lem_1183 {R : Type} [CommRing R] (l D D' : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.aux_sym_5421 𝓜 l (D + D') v u = κ.aux_sym_5421 𝓜 l D v u * v κ.top ^ D' := by
  simp only [aux_sym_371.aux_sym_5421, pow_add]
  ring

theorem eq_of_ring_hom_lem_64 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (v : Φ → R)
    (u : Bool → Rˣ) (i : AuxStruct14 Φ s) :
    κ.aux_sym_8097 𝓜 (fun g => f (v g)) (fun b => Units.map f (u b)) i = f (κ.aux_sym_8097 𝓜 v u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [aux_sym_371.aux_sym_8097, ← map_zpow]

theorem eq_of_ring_hom_lem_78 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (l D : ℕ) (v : Φ → R)
    (u : Bool → Rˣ) :
    κ.aux_sym_5421 𝓜 l D (fun g => f (v g)) (fun b => Units.map f (u b)) = f (κ.aux_sym_5421 𝓜 l D v u) := by
  simp [aux_sym_371.aux_sym_5421, ← map_inv, ← map_pow]

theorem witt_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    {v v' : Φ → WittVector p R} (u : Bool → (WittVector p R)ˣ)
    (h : ∀ g, WittVector.truncate n (v g) = WittVector.truncate n (v' g)) (i : AuxStruct14 Φ s) :
    WittVector.truncate n (κ.aux_sym_8097 𝓜 v u i) = WittVector.truncate n (κ.aux_sym_8097 𝓜 v' u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [aux_sym_371.aux_sym_8097, h]

theorem witt_coeff_eq_of_prime_lem_7 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (l D : ℕ)
    (v : Φ → WittVector p R) (u : Bool → (WittVector p R)ˣ) :
    (κ.aux_sym_5421 𝓜 l D v u).coeff 0 = (v (𝓜.aux_sym_4184 κ.frame)).coeff 0 ^ l * (v κ.top).coeff 0 ^ D *
      ((((u κ.side)⁻¹ ^ κ.N : (WittVector p R)ˣ) : WittVector p R)).coeff 0 := by
  simp only [aux_sym_371.aux_sym_5421, ← WittVector.constantCoeff_apply, map_mul, map_pow]
end Tower

section Weight
variable (p : ℕ) [Fact p.Prime]

def aux_sym_8158 {ι : Type} {dep : ι → ℕ} (a : aux_sym_87 dep) : ℤ :=
  Finsupp.weight (fun v : aux_sym_384 dep => (p : ℤ) ^ v.1.2) a

omit [Fact p.Prime] in
theorem aux_eq_lem_3414 {ι : Type} {dep : ι → ℕ} (a b : aux_sym_87 dep) :
    aux_sym_8158 p (a + b) = aux_sym_8158 p a + aux_sym_8158 p b := map_add _ _ _

omit [Fact p.Prime] in
theorem aux_eq_zero_lem_186 {ι : Type} {dep : ι → ℕ} : aux_sym_8158 p (0 : aux_sym_87 dep) = 0 :=
  map_zero _

theorem aux_eq_lem_10467 {ι : Type} (n : ℕ) (a : aux_sym_87 fun _ : ι => n) :
    aux_sym_377 p 1 a * (p : ℝ) ^ n = p * (aux_sym_8158 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, aux_sym_8158, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, aux_sym_3308]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem aux_iff_lem_100 {ι : Type} {n : ℕ} (hn : 0 < n) (a : aux_sym_87 fun _ : ι => n) (k : ℝ) :
    aux_sym_377 p 1 a ≤ k ↔ (aux_sym_8158 p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := aux_eq_lem_10467 p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (aux_sym_8158 p a : ℝ) = aux_sym_377 p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le,
    fun h => le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem aux_mem_lem_746 {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K 1 0 := by
  classical
  rw [aux_sym_6919]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def coeffDef_30 (x : ℤ) :
    AddSubgroup (AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ submoduleDef_45 p _ K 1 (N * aux_sym_377 p 1 J) ∧
    (x < aux_sym_8158 p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    have e : ((G + H).coeff J).coeff a = (G.coeff J).coeff a + (H.coeff J).coeff a := by simp
    refine ⟨?_, fun h => ?_⟩
    · rw [e]; exact add_mem (hG J a).1 (hH J a).1
    · rw [e, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

omit [Fact p.Prime] in
theorem coeff_iff_lem_8 {x : ℤ} {G : AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n} :
    G ∈ coeffDef_30 (ι := ι) (κ := κ) p n N x ↔ ∀ J a,
      (G.coeff J).coeff a ∈ submoduleDef_45 p _ K 1 (N * aux_sym_377 p 1 J) ∧
        (x < aux_sym_8158 p a → (G.coeff J).coeff a = 0) := Iff.rfl

omit [Fact p.Prime] in
theorem aux_mem_lem_1227 {h : AuxStruct4 K fun _ : Φ => n} (hh : h ∈ submoduleDef_45 p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈
      coeffDef_30 p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with aux_sym_5952
  · rw [coeff_C]
    split_ifs with ha
    · subst aux_sym_5952 ha
      refine ⟨by simpa [aux_sym_377] using hh, fun h => ?_⟩
      rw [aux_eq_zero_lem_186] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

omit [Fact p.Prime] in
theorem mvpoly_mem_of_coeff_lem {P : AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ submoduleDef_45 p _ K 1 (N * aux_sym_377 p 1 J)) :
    (MvPolynomial.map C P : AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈
      coeffDef_30 p n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [aux_eq_zero_lem_186]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem aux_mem_lem_401 (v : aux_sym_384 fun _ : ι => n) :
    (C (X v) : AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈
      coeffDef_30 p n N ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with aux_sym_5952
  · subst aux_sym_5952
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [aux_sym_377] using aux_mem_lem_746 p (1 : K),
        fun h => absurd h (by subst ha; simp [aux_sym_8158, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def finsetDef_270 : aux_sym_6310.aux_sym_6440 (AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := coeffDef_30 p n N
  one := by simpa using aux_mem_lem_1227 (ι := ι) (κ := κ) (N := N) (aux_mem_lem_746 p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have aux_sym_5952 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := aux_sym_3570 (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← aux_lem_25787, aux_sym_5952] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, aux_eq_lem_3414] at h
      rcases lt_or_ge x (aux_sym_8158 p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem aux_mono_lem_148 : Monotone (finsetDef_270 (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem alg_hom_mem_lem_36 (c : K) :
    algebraMap K (AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
      (finsetDef_270 p n N).F 0 := by
  have : algebraMap K (AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact aux_mem_lem_1227 (aux_mem_lem_746 p c) le_rfl

omit [Fact p.Prime] in
theorem aux_mem_lem_2316 {S : Type} [CommRing S] (Ψ : aux_sym_6310.aux_sym_6440 S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ}
  (𝓜 : AuxNs400 γ s Φ B) (κ : aux_sym_371 Φ B s) (n : ℕ)

def auxDef_8061 (ρ : aux_sym_3628 p Φ (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : Fin s => n)) :
    aux_sym_3628 p Φ (AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : AuxStruct14 Φ s => n) fun _ : Fin s => n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

def auxDef_8576 :
    aux_sym_3628 p (AuxStruct14 Φ s) (AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : AuxStruct14 Φ s => n) fun _ : Fin s => n) :=
  aux_sym_3628.map C (aux_sym_3790 p (fun _ : AuxStruct14 Φ s => n) (AuxStruct4 K fun _ : Φ => n))

def coeffDef_25 (l E : ℕ) (ρ : aux_sym_3628 p Φ (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : Fin s => n))
    (R : AuxStruct4 K fun _ : AuxStruct14 Φ s => n) :
    AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : AuxStruct14 Φ s => n) fun _ : Fin s => n :=
  (κ.aux_sym_5421 𝓜 l E (auxDef_8061 p n ρ) 1).coeff 0 ^ p ^ (n - 1) *
    ev K _ (auxDef_8576 p n * κ.aux_sym_8097 𝓜 (auxDef_8061 p n ρ) 1) R

variable {p} in
theorem of_witt_lem_54 {S : Type} [CommRing S] {Ψ : aux_sym_6310.aux_sym_6440 S} {m : ℕ} {w : Φ → WittVector p S}
    (hw : ∀ f, aux_sym_6310.aux_sym_3264 Ψ 0 m (w f)) (i : AuxStruct14 Φ s) : aux_sym_6310.aux_sym_3264 Ψ 0 m (κ.aux_sym_8097 𝓜 w 1 i) := by
  rcases i with (_ | g) | (_ | i) | i
  · simpa [aux_sym_371.aux_sym_8097] using hw (𝓜.inv κ.top)
  · simpa [aux_sym_371.aux_sym_8097] using (hw g).mul (hw (𝓜.inv κ.top))
  · simpa [aux_sym_371.aux_sym_8097] using (aux_sym_6310.aux_sym_3264.aux_sym_62 : aux_sym_6310.aux_sym_3264 Ψ 0 m (1 : WittVector p S))
  · simpa [aux_sym_371.aux_sym_8097] using hw (𝓜.fr κ.frame i)
  · simpa [aux_sym_371.aux_sym_8097] using hw (𝓜.inv (𝓜.fr κ.frame i))

variable {p κ n} in
theorem mem_of_coeff_lem_9 (hn : 0 < n) (N : ℝ) (ρ : aux_sym_3628 p Φ (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : Fin s => n))
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDef_45 p _ K 1 (N * aux_sym_377 p 1 J)) (l E k : ℕ)
    (R : AuxStruct4 K fun _ : AuxStruct14 Φ s => n) (hR : R ∈ submoduleDef_45 p _ K 1 k) :
    coeffDef_25 p 𝓜 κ n l E ρ R ∈ (finsetDef_270 p n N).F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := finsetDef_270 (K := K) (Φ := Φ) (ι := AuxStruct14 Φ s) (κ := Fin s) p n N
  have hw : ∀ f, aux_sym_6310.aux_sym_3264 Ψ 0 (n - 1) (auxDef_8061 p n ρ f) := fun f =>
    aux_sym_6310.aux_sym_3264.aux_sym_62.add fun j hj => by
      rw [WittVector.map_coeff, zero_mul]
      exact mvpoly_mem_of_coeff_lem (hρ f j (by omega))
  have aux_sym_5944 : ∀ i, aux_sym_6310.aux_sym_3264 Ψ 1 (n - 1) (auxDef_8576 p n i) := fun i j hj => by
    rw [auxDef_8576, aux_sym_3628.map, WittVector.map_coeff, AuxNs5079.coeff_eq_lem_45 (by omega : j < n),
      one_mul]
    exact aux_mem_lem_401 _
  have hg : aux_sym_6310.aux_sym_3264 Ψ 0 (n - 1) (κ.aux_sym_5421 𝓜 l E (auxDef_8061 p n ρ) 1) := by
    simp only [aux_sym_371.aux_sym_5421, Pi.one_apply, inv_one, one_pow, Units.val_one, mul_one]
    exact (((hw _).pow l).mul ((hw _).pow E)).aux_lem_439 (by ring)
  have h_step_36098 : (κ.aux_sym_5421 𝓜 l E (auxDef_8061 p n ρ) 1).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    aux_mem_lem_2316 Ψ (by simpa using hg 0 (Nat.zero_le _)) _
  have hz : ∀ i, aux_sym_6310.aux_sym_3264 Ψ 1 (n - 1) (auxDef_8576 p n i * κ.aux_sym_8097 𝓜 (auxDef_8061 p n ρ) 1 i) :=
    fun i => ((aux_sym_5944 i).mul (of_witt_lem_54 𝓜 κ hw i)).aux_lem_439 (by ring)
  have aux_sym_398 : ev K _ (auxDef_8576 p n * κ.aux_sym_8097 𝓜 (auxDef_8061 p n ρ) 1) R ∈
      Ψ.F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
    refine aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_alg_hom_lem Ψ aux_mono_lem_148 alg_hom_mem_lem_36 (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_) fun a ha => ?_
    · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
      rw [one_mul] at this
      exact this
    · have := (aux_iff_lem_100 p hn a k).1 (aux_sym_6919.1 hR a ha)
      change aux_sym_8158 p a ≤ _
      exact_mod_cast this
  unfold coeffDef_25
  simpa only [zero_add] using Ψ.mul h_step_36098 aux_sym_398
end Universal

section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} {s : ℕ}
  (𝓜 : AuxNs400 γ s Φ B) (κ : aux_sym_371 Φ B s)

def algHomOptionDef_2 (n : ℕ) : AuxStruct4 K (fun _ : Option Φ => n) →ₐ[K] AuxStruct4 K fun _ : AuxStruct14 Φ s => n :=
  ev K _ fun o => aux_sym_3790 p (fun _ : AuxStruct14 Φ s => n) K (Sum.inl o)

variable {p} in
omit [Fact p.Prime] [CharP K p] in
theorem eq_of_option_lem_78 {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : aux_sym_3628 p (AuxStruct14 Φ s) S)
    (X : AuxStruct4 K fun _ : Option Φ => n) :
    ev K _ z (algHomOptionDef_2 p n X) = ev K _ (fun o => z (Sum.inl o)) X := by
  have h : (ev K _ z).comp (algHomOptionDef_2 (s := s) p n) = ev K _ (fun o => z (Sum.inl o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, algHomOptionDef_2, aux_lem_23598]
    rw [AuxNs5079.coeff_eq_lem_45 (dep := fun _ : AuxStruct14 Φ s => n) (l := Sum.inl v.1.1) v.2, aux_lem_23598]
    rfl
  exact DFunLike.congr_fun h X

variable {p} in
omit [CharP K p] in
theorem mem_of_option_lem_7 {n : ℕ} (hn : 0 < n) {X : AuxStruct4 K fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ submoduleDef_45 p _ K 1 c) : algHomOptionDef_2 (s := s) p n X ∈ submoduleDef_45 p _ K 1 c := by
  have h : aeval (fun v : aux_sym_384 (fun _ : Option Φ => n) =>
      (aux_sym_3790 p (fun _ : AuxStruct14 Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X ∈
      (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v : aux_sym_384 (fun _ : AuxStruct14 Φ s => n) => (p : ℤ) ^ v.1.2).F
        ⌊c * (p : ℝ) ^ (n - 1)⌋ := by
    refine aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_alg_hom_lem _ (aux_sym_6310.aux_mono_lem_153 _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact aux_sym_6310.aux_mem_lem_2219 _ a)
      (fun v : aux_sym_384 (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_)
      fun a ha => ?_
    · rw [AuxNs5079.coeff_eq_lem_45 v.2]
      exact aux_sym_6310.aux_mem_lem_2527 _ _
    · exact Int.le_floor.2 (by exact_mod_cast (aux_iff_lem_100 p hn a c).1 (aux_sym_6919.1 hX a ha))
  have e : algHomOptionDef_2 (s := s) p n X = aeval (fun v : aux_sym_384 (fun _ : Option Φ => n) =>
      (aux_sym_3790 p (fun _ : AuxStruct14 Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X := rfl
  rw [e, aux_sym_6919]
  intro b hb
  rw [aux_iff_lem_100 p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

variable {p 𝓜 κ} in
theorem witt_coeff_eq_lem_32 [Finite Φ] (clear : wittPrimeCoeffDef_6) {n : ℕ} (hn : 0 < n) (c k : ℕ)
    (H : AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : AuxStruct14 Φ s => n)
    (hH : ∀ a, H.coeff a ∈ submoduleDef_45 p _ K 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < aux_sym_8158 p a → H.coeff a = 0)) :
    ∃ R' : AuxStruct4 K (fun _ : AuxStruct14 Φ s => n), R' ∈ submoduleDef_45 p _ K 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (v : aux_sym_3628 p Φ S) (u : Bool → (WittVector p S)ˣ),
        ev K _ (κ.aux_sym_8097 𝓜 v u) R' = ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          aevalTower (ev K _ v) (fun x => (κ.aux_sym_8097 𝓜 v u x.1.1).coeff x.1.2) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : AuxStruct4 K fun _ : Φ => n) (hh : h ∈ submoduleDef_45 p _ K 1 c) => clear p K Φ n c h hn hh
  choose aux_sym_491 h_step_51560 h_step_18203 using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * algHomOptionDef_2 p n (aux_sym_491 (H.coeff a) (hH a).1),
    sum_mem fun a ha => ?_, ?_⟩
  · have hk : aux_sym_377 p 1 a ≤ k := by
      rw [aux_iff_lem_100 p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : AuxStruct4 K fun _ : AuxStruct14 Φ s => n) ∈ submoduleDef_45 p _ K 1 k := by
      rw [aux_sym_6919]
      intro b hb
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact hk
    have h2 := mem_of_option_lem_7 (s := s) hn (c := ((n * c : ℕ) : ℝ))
      (aux_sym_6919.2 fun b hb => le_of_eq (aux_iff_lem_956.1 (h_step_51560 (H.coeff a) (hH a).1) b hb))
    simpa using aux_sym_3570 h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : aux_sym_87 fun _ : AuxStruct14 Φ s => n) (r : AuxStruct4 K fun _ : Φ => n),
        aevalTower (ev K _ v) (fun x => (κ.aux_sym_8097 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) =
          ev K _ v r * ev K _ (κ.aux_sym_8097 𝓜 v u) (monomial a 1) := fun a r => by
      change eval₂ (ev K (fun _ : Φ => n) v).toRingHom (fun x : aux_sym_384 (fun _ : AuxStruct14 Φ s => n) =>
        (κ.aux_sym_8097 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => κ.aux_sym_8097 𝓜 v u (Sum.inl o)) =
        fun o => o.elim 1 v * v (𝓜.inv κ.top) := rfl
    rw [map_mul, eq_of_option_lem_78, e, h_step_18203 _ _ S (v (𝓜.inv κ.top)) v, hm]
    ring
end Clear

section Points
variable {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B)

theorem aux_lem_30006 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : aux_decl_954 𝓜 c T Θ v) :
    aux_decl_954 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, aux_sym_636 (fun g => f (c g)) (fun i => f (T i)) P = f (aux_sym_636 c T P) := fun P => by
    rw [aux_sym_636, aux_sym_636, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, mvpolyPolyEvalDef_14 (fun g => f (c g)) (fun i => f (T i)) (f Θ) a =
      f (mvpolyPolyEvalDef_14 c T Θ a) := fun a => by
    rw [mvpolyPolyEvalDef_14, mvpolyPolyEvalDef_14, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
    fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem of_mvpoly_ideal_lem_42 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → R} (h : AuxNs1139 I c) :
    AuxNs1139 I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _
end Points

section Trunc
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem mvpoly_alg_hom_eq_lem_47 {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : AuxStruct4 K dep) : ev K dep (aux_sym_3790 p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (aux_sym_3790 p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [aux_lem_23598, AuxNs5079.coeff_lem_88 (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem ring_hom_eq_lem_88 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : aux_sym_3628 p ι S) (Q : AuxStruct4 K dep) :
    ev K dep (aux_sym_3628.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (aux_eq_lem_16167 (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def idealDef_51 : Ideal (AuxStruct4 S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ aux_sym_377 p 1 J})

abbrev auxDef_5165 : Type := AuxStruct4 S (fun _ : Fin s => n) ⧸ idealDef_51 p S s n t

def idealDef_65 : aux_sym_3628 p (Fin s) (auxDef_5165 p S s n t) := aux_sym_3628.map (Ideal.Quotient.mk _) (aux_sym_3790 p _ S)

def wittRingHomAlgHomDef_3 : WittVector p S →+* WittVector p (auxDef_5165 p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem mvpoly_ideal_lem_23 {K : Type} [CommRing K] [Algebra K S] (Q : AuxStruct4 K fun _ : Fin s => n) :
    ev K _ (idealDef_65 p S s n t) Q =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← mvpoly_alg_hom_eq_lem_47 p]
  exact (aux_eq_lem_16167 (Ideal.Quotient.mkₐ K (idealDef_51 p S s n t)) (aux_sym_3790 p _ S) Q).symm

omit [Fact p.Prime] in
theorem ideal_alg_hom_lem (x : S) :
    Ideal.Quotient.mk (idealDef_51 p S s n t) (C x) = algebraMap S (auxDef_5165 p S s n t) x := rfl

theorem coeff_eq_of_ideal_lem_2 {P P' : AuxStruct4 S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (idealDef_51 p S s n t) P = Ideal.Quotient.mk _ P')
    {J : aux_sym_87 fun _ : Fin s => n} (aux_sym_5952 : aux_sym_377 p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, idealDef_51, mem_ideal_span_monomial_image] at h
  by_contra aux_sym_8036
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 aux_sym_8036)
  have : aux_sym_377 p 1 J' ≤ aux_sym_377 p 1 J := by
    rw [← add_tsub_cancel_of_le hle, aux_lem_25787]
    exact le_add_of_nonneg_right (aux_le_lem_931 (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ aux_sym_377 p 1 J' := hJ'
  linarith
end Trunc

section Evaluation
variable {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type}
  [CommRing S] {n t : ℕ} {K : Type} [CommRing K] [Algebra K S] (κ : aux_sym_371 Φ B s)

variable (n) in
def auxDef_4861 (v : aux_sym_3628 p Φ S) (u : Bool → (WittVector p S)ˣ) :
    AuxStruct4 (AuxStruct4 K fun _ : Φ => n) (fun _ : AuxStruct14 Φ s => n) →ₐ[K] S :=
  aevalTower (ev K _ v) fun x => (κ.aux_sym_8097 𝓜 v u x.1.1).coeff x.1.2

variable (t) in
def idealDef_59 (v : aux_sym_3628 p Φ S) (u : Bool → (WittVector p S)ˣ) :
    (AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : AuxStruct14 Φ s => n) fun _ : Fin s => n) →ₐ[K]
      auxDef_5165 p S s n t :=
  (Ideal.Quotient.mkₐ K _).comp (mapAlgHom (auxDef_4861 𝓜 n κ v u))

theorem witt_mvpoly_lem_11 (v : aux_sym_3628 p Φ S) (u : Bool → (WittVector p S)ˣ)
    (P : AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : Fin s => n) :
    idealDef_59 𝓜 t κ v u (MvPolynomial.map C P) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (auxDef_5165 p S s n t)) (v f)).toRingHom
        (fun x : aux_sym_384 (fun _ : Fin s => n) => (idealDef_65 p S s n t x.1.1).coeff x.1.2) P := by
  have h : (idealDef_59 (K := K) (n := n) 𝓜 t κ v u).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (auxDef_5165 p S s n t)) (v f)).toRingHom
        (fun x : aux_sym_384 (fun _ : Fin s => n) => (idealDef_65 p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [idealDef_59, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, auxDef_4861,
        aevalTower_C, Ideal.Quotient.mkₐ_eq_mk, ideal_alg_hom_lem]
      exact (aux_eq_lem_16167 (IsScalarTower.toAlgHom K S (auxDef_5165 p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [idealDef_59, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
        idealDef_65, aux_sym_3628.map, WittVector.map_coeff, AuxNs5079.coeff_lem_88]
  exact DFunLike.congr_fun h P

def wittCoeffEvalDef {A : Type} [CommRing A] [Algebra K A]
    (ρ : aux_sym_3628 p Φ (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : Fin s => n)) (w : aux_sym_3628 p Φ A)
    (ε : aux_sym_3628 p (Fin s) A) : aux_sym_3628 p Φ A := fun f =>
  1 + WittVector.map
    (eval₂Hom (ev K _ w).toRingHom fun x : aux_sym_384 (fun _ : Fin s => n) => (ε x.1.1).coeff x.1.2) (ρ f)

theorem witt_lem_21 (v : aux_sym_3628 p Φ S) (u : Bool → (WittVector p S)ˣ)
    (ρ : aux_sym_3628 p Φ (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : Fin s => n)) (f : Φ) :
    WittVector.map (idealDef_59 (K := K) (n := n) 𝓜 t κ v u).toRingHom (auxDef_8061 p n ρ f) =
      wittCoeffEvalDef ρ (fun g => wittRingHomAlgHomDef_3 p S s n t (v g)) (idealDef_65 p S s n t) f := by
  rw [auxDef_8061, map_add, map_one, wittCoeffEvalDef]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact witt_mvpoly_lem_11 𝓜 κ v u _

theorem witt_eq_lem_13 (v : aux_sym_3628 p Φ S) (u : Bool → (WittVector p S)ˣ)
    (i : AuxStruct14 Φ s) :
    WittVector.truncate n (WittVector.map (idealDef_59 (K := K) (n := n) 𝓜 t κ v u).toRingHom
      (auxDef_8576 p n i)) = WittVector.truncate n (wittRingHomAlgHomDef_3 p S s n t (κ.aux_sym_8097 𝓜 v u i)) := by
  refine AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => ?_
  rw [WittVector.map_coeff, wittRingHomAlgHomDef_3, WittVector.map_coeff, auxDef_8576, aux_sym_3628.map,
    WittVector.map_coeff, AuxNs5079.coeff_eq_lem_45 (dep := fun _ : AuxStruct14 Φ s => n) hj,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, idealDef_59, AlgHom.comp_apply, mapAlgHom_apply,
    map_C, RingHom.coe_coe, auxDef_4861, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk, ideal_alg_hom_lem]
  rfl
end Evaluation

end aux_sym_5167.V.aux_sym_7037.AuxNs207.WittMvpolyNs22
