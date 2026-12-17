import Proofs.Matrix.MatrixDetSubmoduleDefs4
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.aux_sym_10
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R] {Λ : AuxStruct24 l} {A : Subring R} {Ψ h_step_17131 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : aux_sym_5046 n R}

variable (H Λ) in
def aux_sym_7723 (ν : Fin l → ℤ) : Prop := ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i ⬝ᵥ ν ≠ 0
theorem aux_sym_7723.aux_sym_191 (h : aux_sym_7723 H Λ ν) : aux_sym_7723 H Λ (-ν) := fun i a b => by rw [dotProduct_neg]; exact neg_ne_zero.2 (h i a b)
theorem aux_lt_lem_574 {v : Fin l → ℤ} (h : 0 ≤ v) (h0 : v ≠ 0) : 0 < v ⬝ᵥ 1 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
  exact Finset.sum_pos' (fun k _ => by simpa using h k) ⟨k, Finset.mem_univ _, by simpa using lt_of_le_of_ne (h k) (Ne.symm hk)⟩
theorem aux_sym_6287 (σ : Std H) : aux_sym_7723 H Λ 1 := fun i a _ => (σ.base.2 i).elim (fun h => (aux_lt_lem_574 h a).ne') fun h e => by
  have := aux_lt_lem_574 (neg_nonneg.2 h) (neg_ne_zero.2 a)
  rw [neg_dotProduct, e] at this; omega
variable (H Λ) in
structure AuxStruct17 (i : Fin n) (ν h_step_20693 ν' : Fin l → ℤ) : Prop where
  mem : H.wt i ∈ Λ
  pos : 0 < H.wt i ⬝ᵥ ν
  zero : H.wt i ⬝ᵥ h_step_20693 = 0
  neg : H.wt i ⬝ᵥ ν' < 0
  aux_sym_395 : ∀ a, a ≠ i → H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → 0 < H.wt a ⬝ᵥ h_step_20693 ∧ 0 < H.wt a ⬝ᵥ ν'
theorem aux_sym_302 (σ : Std H) (hν : aux_sym_7723 H Λ ν) (h : ∃ i, H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0) :
    ∃ i h_step_20693 ν', H.wt i ⬝ᵥ μ < 0 ∧ AuxStruct17 H Λ i ν h_step_20693 ν' := by
  obtain ⟨i, hi, aux_sym_6281⟩ := Set.exists_min_image {i | H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0} (fun i => H.wt i ⬝ᵥ ν) (Set.toFinite _) h
  obtain ⟨h1, h2, h3⟩ := hi
  obtain ⟨j, e⟩ := aux_sym_2786 σ i
  obtain ⟨_, ρ, c⟩ := σ.aux_sym_3150 (aux_sym_3209 h2.ne') e
  refine ⟨i, (2 : ℤ) • ν - (H.wt i ⬝ᵥ ν) • ρ, (4 : ℤ) • ν - (2 * (H.wt i ⬝ᵥ ν) + 1) • ρ, h3, h1, h2, ?_, ?_, fun a a1 a2 a3 => ?_⟩ <;>
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  · rw [c.two]; omega
  · rw [c.two]; omega
  have aux_sym_6691 := (c.aux_sym_2926 a).2
  by_cases k : 0 < H.wt a ⬝ᵥ ρ
  · obtain ⟨b, hb⟩ := aux_decl_44 c k
    have e1 := H.aux_sym_8744 _ _ _ hb
    have aux_sym_3389 : H.wt b ≠ 0 := fun z => a1 (H.one _ _ (by rw [e1, z, add_zero]) (aux_sym_3209 a3.ne'))
    have aux_sym_8407 : H.wt b ∈ Λ := by simpa [e1] using sub_mem a2 h1
    obtain ⟨b', e'⟩ := aux_sym_2786 σ b
    have e2 : ∀ s, H.wt a ⬝ᵥ s = H.wt i ⬝ᵥ s + H.wt b ⬝ᵥ s := fun s => by rw [e1, add_dotProduct]
    have aux_sym_1323 := hν b aux_sym_3389 aux_sym_8407
    have aux_sym_1492 := e2 ν
    have aux_sym_4257 := e2 μ
    have aux_sym_9620 := aux_eq_lem_16109 e' ν
    have aux_sym_4065 := aux_eq_lem_16109 e' μ
    have aux_sym_3922 : 0 < H.wt b ⬝ᵥ ν := by
      by_contra f
      by_cases f' : H.wt a ⬝ᵥ μ < 0
      · have : H.wt i ⬝ᵥ ν ≤ H.wt a ⬝ᵥ ν := aux_sym_6281 a ⟨a2, a3, f'⟩
        omega
      · have : H.wt i ⬝ᵥ ν ≤ H.wt b' ⬝ᵥ ν := aux_sym_6281 b' ⟨aux_mem_lem_1490 e' aux_sym_8407, by omega, by omega⟩
        omega
    have := mul_nonneg h2.le (sub_nonneg.2 aux_sym_6691)
    constructor <;> nlinarith
  · have := mul_nonneg h2.le (neg_nonneg.2 (not_lt.1 k))
    constructor <;> nlinarith
theorem AuxStruct17.aux_lem_95 {h_step_20693 ν'} (d : AuxStruct17 H Λ i ν h_step_20693 ν') (σ : Std H) (hν : aux_sym_7723 H Λ ν) {a} (h : H.wt a ∈ Λ) (p : 0 < H.wt a ⬝ᵥ h_step_20693) :
    a ≠ i ∧ 0 < H.wt a ⬝ᵥ ν := by
  obtain ⟨b, e⟩ := aux_sym_2786 σ a
  have q0 := hν a (aux_sym_3209 p.ne') h
  have aux_sym_1323 := aux_eq_lem_16109 e h_step_20693
  have aux_sym_1492 := d.aux_sym_395 b (fun f => by rw [f, d.zero] at aux_sym_1323; omega) (aux_mem_lem_1490 e h)
  rw [aux_eq_lem_16109 e, aux_sym_1323] at aux_sym_1492
  exact ⟨fun f => by rw [f, d.zero] at p; omega, by omega⟩
theorem aux_lem_21275 (σ : Std H) (hμ : aux_sym_7723 H Λ μ) {P : (Fin l → ℤ) → Prop}
    (st : ∀ i ν h_step_20693 ν', aux_sym_7723 H Λ ν → aux_sym_7723 H Λ ν' → H.wt i ⬝ᵥ μ < 0 → AuxStruct17 H Λ i ν h_step_20693 ν' → P ν' → P ν)
    (b : ∀ ν, (∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν → 0 < H.wt i ⬝ᵥ μ) → P ν) (hν : aux_sym_7723 H Λ ν) : P ν := by
  obtain ⟨N, hN⟩ : ∃ N, {i | H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0}.ncard < N := ⟨_, Nat.lt_succ_self _⟩
  induction N generalizing ν with
  | zero => omega
  | succ N ih =>
    by_cases h : ∃ i, H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0
    · obtain ⟨i, h_step_20693, ν', h3, d⟩ := aux_sym_302 σ hν h
      have aux_sym_5336 : ∀ a, H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → H.wt a ⬝ᵥ ν' ≠ 0 ∧ (H.wt a ⬝ᵥ ν' < 0 → H.wt a ⬝ᵥ μ < 0) := fun a b c => by
        by_cases f : a = i
        · rw [f]; exact ⟨d.neg.ne, fun _ => h3⟩
        · have := d.aux_sym_395 a f b c; omega
      have aux_sym_5555 : ∀ a, H.wt a ≠ 0 → H.wt a ∈ Λ → H.wt a ⬝ᵥ ν' ≠ 0 ∧ (0 < H.wt a ⬝ᵥ ν' → H.wt a ⬝ᵥ μ < 0 → 0 < H.wt a ⬝ᵥ ν) := fun a b c => by
        obtain ⟨a', e'⟩ := aux_sym_2786 σ a
        have q0 := hν a b c
        have aux_sym_1323 := aux_sym_5336 a c
        have aux_sym_1492 := aux_sym_5336 a' (aux_mem_lem_1490 e' c)
        rw [aux_eq_lem_16109 e', aux_eq_lem_16109 e', aux_eq_lem_16109 e'] at aux_sym_1492
        omega
      have r : aux_sym_7723 H Λ ν' := fun a b c => (aux_sym_5555 a b c).1
      refine st i ν h_step_20693 ν' hν r h3 d (ih r (lt_of_lt_of_le (Set.ncard_lt_ncard ?_ (Set.toFinite _)) (Nat.le_of_lt_succ hN)))
      exact ⟨fun a c => ⟨c.1, (aux_sym_5555 a (aux_sym_3209 c.2.1.ne') c.1).2 c.2.1 c.2.2, c.2.2⟩, fun c => d.neg.not_gt (c ⟨d.mem, d.pos, h3⟩).2.1⟩
    · exact b ν fun i a c => lt_of_le_of_ne (not_lt.1 fun e => h ⟨i, a, c, e⟩) (hμ i (aux_sym_3209 c.ne') a).symm
theorem aux_mem_lem_19 (Λ : AuxStruct24 l) : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
theorem aux_sym_4018 (γ : AuxStruct77 H R) : g ∈ aux_sym_10408 H Λ ⊤ ν ↔ aux_sym_10576 H.L g ∧ g - 1 ∈ AuxStruct242 H R (aux_sym_326 Λ ν 0) :=
  ⟨fun h => (γ.aux_eq_lem_9305 (aux_mem_lem_19 Λ)).ge h, fun h => (γ.aux_eq_lem_9305 (aux_mem_lem_19 Λ)).le h⟩
theorem aux_mem_lem_742 {S : Submonoid (aux_sym_5046 n R)} {s : List (Fin n)} {a : aux_sym_3583 n R} (h : ∀ i ∈ s, x H i (a i) ∈ S) : F H s a ∈ S :=
  list_prod_mem fun _ b => by obtain ⟨i, c, rfl⟩ := List.mem_map.1 b; exact h i c
theorem split (γ : AuxStruct77 H R) (h1 : H.wt i ∈ Λ) (h2 : 0 < H.wt i ⬝ᵥ ν) (hg : g ∈ aux_sym_10408 H Λ ⊤ ν) :
    ∃ u ∈ U H ⊤ {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν ∧ v ≠ H.wt i}, ∃ a, g = u * x H i a := by
  classical
  obtain ⟨s, nd, hs⟩ : ∃ s : List (Fin n), s.Nodup ∧ ∀ a, a ∈ s ↔ a ≠ i ∧ H.wt a ∈ aux_sym_326 Λ ν 0 :=
    ⟨((Finset.univ.filter fun a => H.wt a ∈ aux_sym_326 Λ ν 0).erase i).toList, Finset.nodup_toList _, by simp⟩
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.aux_sym_110 (aux_mem_lem_19 Λ) (s := s.concat i) (List.Nodup.concat (fun b => ((hs i).1 b).1 rfl) nd) (fun a => by
    rw [List.concat_eq_append, List.mem_append, List.mem_singleton, hs]
    by_cases f : a = i
    · exact iff_of_true (Or.inr f) (f ▸ ⟨h1, h2⟩)
    · simp [f]) ((aux_sym_4018 γ).1 hg)
  refine ⟨F H s a, aux_mem_lem_742 fun b c => ?_, a i, by simp [F]⟩
  obtain ⟨c1, c2⟩ := (hs b).1 c
  exact aux_mem_lem_1901 (aux_ne_zero_lem_181 c2) ⟨c2.1, c2.2, fun f => c1 (H.one _ _ f (aux_ne_zero_lem_181 c2))⟩ trivial
section
variable (γ : AuxStruct77 H R) (σ : Std H) {Z : Set (aux_sym_5046 n R)}
  (aux_sym_5944 : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a, ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z, x H i a * z = x H j b * z') (hμ : aux_sym_7723 H Λ μ)
include γ σ aux_sym_5944 hμ
theorem AuxNs225 (hν : aux_sym_7723 H Λ ν) (hg : g ∈ aux_sym_10408 H Λ ⊤ ν) {z} (hz : z ∈ Z) : ∃ u ∈ aux_sym_10408 H Λ ⊤ μ, ∃ z' ∈ Z, g * z = u * z' := by
  refine aux_lem_21275 σ hμ (P := fun ν => ∀ g ∈ aux_sym_10408 H Λ ⊤ ν, ∀ z ∈ Z, ∃ u ∈ aux_sym_10408 H Λ ⊤ μ, ∃ z' ∈ Z, g * z = u * z')
    (fun i ν h_step_20693 ν' _ _ _ d ih g hg z hz => ?_) (fun ν h g hg z hz => ⟨g, aux_mem_lem_1318 hg fun i _ b => ⟨b.1, h i b.1 b.2⟩, z, hz, rfl⟩) hν g hg z hz
  obtain ⟨j, e⟩ := aux_sym_2786 σ i
  obtain ⟨v, aux_sym_6589, a, rfl⟩ := split γ d.mem d.pos hg
  obtain ⟨b, z', hz', e1⟩ := aux_sym_5944 i j (aux_sym_3209 d.pos.ne') d.mem e a z hz
  rw [mul_assoc, e1, ← mul_assoc]
  exact ih _ (mul_mem (aux_mem_lem_1318 aux_sym_6589 fun a _ c => ⟨c.1, (d.aux_sym_395 a (fun f => c.2.2 (by rw [f])) c.1 c.2.1).2⟩)
    (aux_mem_lem_2095 (aux_mem_lem_1490 e d.mem) (by have := d.neg; rw [aux_eq_lem_16109 e]; omega) trivial)) z' hz'
theorem AuxNs334 (h1 : 1 ∈ Z) (hT : ∀ u, ∀ z ∈ Z, aux_sym_2003 H u * z ∈ Z) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ aux_sym_10408 H Λ ⊤ μ, ∃ z ∈ Z, g = u * z := by
  have := aux_lem_28196 (P := fun g => ∀ u ∈ aux_sym_10408 H Λ ⊤ μ, ∀ z ∈ Z, ∃ u' ∈ aux_sym_10408 H Λ ⊤ μ, ∃ z' ∈ Z, g * (u * z) = u' * z')
    (fun t _ u a z b => ?_) (fun i a b c _ u d z f => ?_) (fun a b pa pb u d z f => ?_) hg 1 (one_mem _) 1 h1
  · simpa using this
  · obtain ⟨y, aux_sym_2778, y2⟩ := aux_eq_lem_13333 (aux_sym_10577 t) a
    exact ⟨y, aux_sym_2778, _, hT t z b, by rw [← mul_assoc, y2, mul_assoc]⟩
  · by_cases k : 0 < H.wt i ⬝ᵥ μ
    · exact ⟨_, mul_mem (aux_mem_lem_2095 b k trivial) d, z, f, (mul_assoc _ _ _).symm⟩
    obtain ⟨u1, p1, aux_sym_7014, p2, aux_sym_838⟩ := AuxNs225 γ σ aux_sym_5944 hμ.aux_sym_191 hμ d f
    rw [aux_sym_838, ← mul_assoc]
    exact AuxNs225 γ σ aux_sym_5944 hμ hμ.aux_sym_191 (mul_mem (aux_mem_lem_2095 b (by have := hμ i a b; rw [dotProduct_neg]; omega) trivial) p1) p2
  · obtain ⟨u1, p1, aux_sym_7014, p2, aux_sym_838⟩ := pb u d z f
    rw [mul_assoc, aux_sym_838]
    exact pa u1 p1 aux_sym_7014 p2
end

abbrev auxDef_3015 (l : ℕ) := (Fin l → ℤ) ≃+ (Fin l → ℤ)
variable (H) in
def aux_sym_87 (w : auxDef_3015 l) (g : aux_sym_5046 n R) : Prop := ∀ a b, H.wt a ≠ w (H.wt b) → g a b = 0
variable (H R) in
def aux_sym_1158 (v : Fin l → ℤ) : aux_sym_5046 n R := diagonal fun a => if H.wt a = v then 1 else 0
variable {w w' : auxDef_3015 l}
theorem aux_sym_87.aux_decl_188 (h : aux_sym_87 H w g) (v) : aux_sym_1158 H R (w v) * g = g * aux_sym_1158 H R v := Matrix.ext fun a b => by
  rw [aux_sym_1158, aux_sym_1158, diagonal_mul, mul_diagonal]
  by_cases f : H.wt a = w (H.wt b)
  · simp [f]
  · simp [h a b f]
theorem aux_sym_87.aux_decl_130 (h : aux_sym_87 H w g) (e : g * g' = 1) : aux_sym_87 H w.symm g' := fun a b f => by
  have : g' * aux_sym_1158 H R (w (H.wt a)) = aux_sym_1158 H R (H.wt a) * g' := by
    rw [← mul_one (g' * _), ← e, mul_assoc, ← mul_assoc _ g, h.aux_decl_188, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
  have := congrFun (congrFun this a) b
  rw [aux_sym_1158, aux_sym_1158, diagonal_mul, mul_diagonal, if_pos rfl, one_mul, if_neg fun z => f (by rw [z, w.symm_apply_apply]), mul_zero] at this
  exact this.symm
theorem aux_sym_87.mul (h : aux_sym_87 H w g) (h' : aux_sym_87 H w' g') : aux_sym_87 H (w'.trans w) (g * g') := fun a b f =>
  Matrix.mul_apply.trans (Finset.sum_eq_zero fun s _ => by
    by_cases k : H.wt s = w' (H.wt b)
    · rw [h a s (by rwa [k]), zero_mul]
    · rw [h' s b k, mul_zero])
theorem aux_lem_5583 (h : g ∈ AuxStruct242 H R {0}) : aux_sym_87 H (.refl _) g := fun a b f => h a b (sub_ne_zero.2 f)
theorem aux_lem_4425 (h : g ∈ T H A) : aux_sym_87 H (.refl _) g := by
  obtain ⟨u, -, rfl⟩ := aux_sym_5469.1 h
  exact aux_lem_5583 (aux_mem_lem_1043 (Set.mem_singleton _) _)
theorem aux_sym_87.aux_sym_76 (h : aux_sym_87 H w g) (h' : aux_sym_87 H w.symm g') : g' * g ∈ AuxStruct242 H R {0} := fun a b f =>
  h'.mul h a b fun z => f (by simpa [sub_eq_zero] using z)
theorem aux_sym_6188 (h : g = g') (a b) : g a b = g' a b := by rw [h]
theorem aux_ne_zero_lem_562 [Nontrivial R] (e : g * g' = 1) (j) : ∃ i, g i j ≠ 0 := by
  by_contra! f
  simpa [Matrix.mul_apply, f] using aux_sym_6188 (mul_eq_one_comm.1 e) j j
theorem aux_sym_87.aux_sym_139 (h : aux_sym_87 H w g) (hj : H.wt j ≠ 0) (e : H.wt i = w (H.wt j)) (a) (f : a ≠ i) : g a j = 0 :=
  h a j fun z => f (H.one _ _ (z.trans e.symm) (z ▸ (map_ne_zero_iff w w.injective).2 hj))
theorem aux_sym_87.conj (h : aux_sym_87 H w g) (hm : aux_sym_10576 H.L g) (hj : H.wt j ≠ 0) (e : H.wt i = w (H.wt j)) (a : R) :
    g * x H j a = x H i (g i j * a) * g := aux_eq_lem_5041 (by rw [hm, aux_sym_10.aux_sym_139 (h.aux_sym_139 hj e), aux_sym_8511, smul_mul_assoc]) a
theorem aux_sym_87.ex [Nontrivial R] (h : aux_sym_87 H w g) (γ : AuxStruct77 H R) (hg : g ∈ G H Λ A) (j) : ∃ i, H.wt i = w (H.wt j) ∧ H.wt i - H.wt j ∈ Λ := by
  obtain ⟨g', -, e⟩ := aux_lem_3476 γ hg
  obtain ⟨i, hi⟩ := aux_ne_zero_lem_562 e j
  exact ⟨i, by_contra fun f => hi (h i j f), by_contra fun f => hi (aux_mem_lem_1235 hg i j f)⟩
def aux_sym_8801 (v ν : Fin l → ℤ) (h : v ⬝ᵥ ν = 2) : auxDef_3015 l := AddEquiv.mk' (Function.Involutive.toPerm (fun s => s - (s ⬝ᵥ ν) • v) fun s => by
    simp only [sub_dotProduct, smul_dotProduct, h, smul_eq_mul]; module) fun s t => by
  show s + t - ((s + t) ⬝ᵥ ν) • v = s - (s ⬝ᵥ ν) • v + (t - (t ⬝ᵥ ν) • v)
  rw [add_dotProduct]; module
theorem aux_eq_lem_16384 {v : Fin l → ℤ} (h : v ⬝ᵥ ν = 2) (s) : aux_sym_8801 v ν h s = s - (s ⬝ᵥ ν) • v := rfl
theorem aux_sym_5505 (c : AuxNs1361 H i j m ν) (two : IsUnit (2 : R)) {p : R} (hp : 2 * p = m) :
    ad H.L R (ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1) = diagonal fun a => ((H.wt a ⬝ᵥ ν : ℤ) : R) * p := by
  rw [aux_eq_lem_5927, aux_sym_7816, aux_sym_7816]
  ext s t
  have := congrArg (Int.cast : ℤ → R) (congrFun (congrFun c.aux_sym_1028 s) t)
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul, smul_eq_mul,
    diagonal_apply] at this
  refine two.mul_left_cancel ?_
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, diagonal_apply]
  simp only [map_apply]
  push_cast at this
  rw [this, ← hp]
  split_ifs <;> ring
theorem small (γ : AuxStruct77 H R) {k : ℤ} (h0 : k ≠ 0) (h1 : -4 ≤ k) (h2 : k ≤ 4) : IsUnit (k : R) := by
  have : IsUnit ((12 : ℤ) : R) := by
    convert (γ.two.mul γ.two).mul γ.three using 1; norm_num
  refine isUnit_of_dvd_unit (Int.cast_dvd_cast _ _ ?_) this
  interval_cases k <;> first | exact (h0 rfl).elim | norm_num
theorem aux_lem_12128 (γ : AuxStruct77 H R) (c : AuxNs1361 H i j m ν) {p a b : R} (hp : 2 * p = m) (e : p * a * b = -1) :
    aux_sym_87 H (aux_sym_8801 _ ν c.two) (x H i a * x H j b * x H i a) := by
  have hi : H.wt i ≠ 0 := aux_sym_3209 (by rw [c.two]; omega)
  have hj := aux_ne_zero_lem_1050 c.aux_sym_2786 hi
  have aux_sym_4350 := aux_eq_lem_16109 c.aux_sym_2786 ν
  have m1 := AddSubgroup.mem_zmultiples (H.wt i)
  have hg : x H i a * x H j b * x H i a ∈ G H (.zmultiples (H.wt i)) ⊤ :=
    mul_mem (mul_mem (aux_mem_lem_2281 hi m1 trivial) (aux_mem_lem_2281 hj (aux_mem_lem_1490 c.aux_sym_2786 m1) trivial)) (aux_mem_lem_2281 hi m1 trivial)
  have D := aux_sym_5505 c γ.two hp
  have hh := Ring.mul_inverse_cancel _ γ.two
  have q : ∀ s, ad H.L R (Pi.single s 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1 = -((((H.wt s ⬝ᵥ ν : ℤ) : R) * p) • (Pi.single s 1 : aux_sym_3583 n R)) := fun s => by
    rw [aux_eq_lem_10312, D, aux_eq_lem_11262]
  have aux_sym_1323 := q i
  have aux_sym_1492 := q j
  have aux_sym_4257 := aux_eq_lem_10312 (L := H.L) (R := R) (Pi.single j 1) (Pi.single i 1)
  rw [aux_sym_4350] at aux_sym_1492
  rw [c.two] at aux_sym_1323 aux_sym_1492
  obtain ⟨h, aux_sym_8600⟩ : ∃ h, ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1 = h := ⟨_, rfl⟩
  rw [aux_sym_8600] at aux_sym_1323 aux_sym_1492 aux_sym_4257 D
  have aux_sym_1878 : ∀ s (a : R) v, x H s a *ᵥ v = v + a • ad H.L R (Pi.single s 1) *ᵥ v + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single s 1) *ᵥ ad H.L R (Pi.single s 1) *ᵥ v := fun s a v => by
    rw [x, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec, pow_two (ad H.L R (Pi.single s 1)), mulVec_mulVec]
  have aux_sym_6612 : x H i a *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [aux_sym_1878, aux_eq_zero_lem_84]; simp
  have r1 : x H i a *ᵥ h = h - (2 * p * a) • (Pi.single i 1 : aux_sym_3583 n R) := by
    rw [aux_sym_1878, aux_sym_1323, mulVec_neg, mulVec_smul, aux_eq_zero_lem_84]; push_cast; module
  have r2 : x H j b *ᵥ h = h + (2 * p * b) • (Pi.single j 1 : aux_sym_3583 n R) := by
    rw [aux_sym_1878, aux_sym_1492, mulVec_neg, mulVec_smul, aux_eq_zero_lem_84]; push_cast; module
  have aux_sym_1252 : x H j b *ᵥ (h - (2 * p * a) • (Pi.single i 1 : aux_sym_3583 n R)) = -h - (2 * p * a) • (Pi.single i 1 : aux_sym_3583 n R) := by
    rw [mulVec_sub, mulVec_smul, r2, aux_sym_1878, aux_sym_4257, mulVec_neg, aux_sym_1492]
    push_cast
    match_scalars <;> first | ring1 | linear_combination 2 * e | linear_combination (2 * p * b) * e + (2 * p ^ 2 * a * b ^ 2) * hh
  have aux_sym_8663 := aux_lem_5962 γ hg h
  rw [← mulVec_mulVec, ← mulVec_mulVec, r1, aux_sym_1252, mulVec_sub, mulVec_neg, r1, mulVec_smul, aux_sym_6612, neg_sub, sub_sub_cancel_left, aux_eq_lem_14178, D] at aux_sym_8663
  intro s t f
  by_contra z
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (by_contra fun y => z (aux_mem_lem_1235 hg s t y) : H.wt s - H.wt t ∈ AddSubgroup.zmultiples (H.wt i))
  have aux_sym_5336 := congrArg (· ⬝ᵥ ν) hk
  simp only [smul_dotProduct, sub_dotProduct, c.two, smul_eq_mul] at aux_sym_5336
  have aux_sym_8407 := c.aux_sym_2926 s
  have aux_sym_6691 := c.aux_sym_2926 t
  have aux_sym_1726 := congrFun (congrFun aux_sym_8663 s) t
  rw [neg_mul, Matrix.neg_apply, mul_diagonal, diagonal_mul] at aux_sym_1726
  refine z (((small γ (k := H.wt s ⬝ᵥ ν + H.wt t ⬝ᵥ ν) (fun y => f ?_) (by omega) (by omega)).mul
    (IsUnit.of_mul_eq_one (a := p) (-(a * b)) (by linear_combination -e))).mul_right_eq_zero.1 ?_)
  · rw [aux_eq_lem_16384, show H.wt t ⬝ᵥ ν = -k by omega, neg_smul, hk]; abel
  · push_cast; linear_combination aux_sym_1726

end aux_sym_6671.aux_sym_5566.aux_sym_10
