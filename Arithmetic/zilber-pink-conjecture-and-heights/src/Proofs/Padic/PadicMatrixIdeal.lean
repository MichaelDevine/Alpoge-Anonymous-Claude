import Proofs.MvPolynomial.MvpolyPowerSeriesMatrix7
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq21

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2111.M
open Matrix aux_sym_6671.aux_sym_2902 aux_sym_6671.Z.AuxNs34 PadicInt
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_138)
variable {p n j : ℕ} [hp : Fact p.Prime] {D : AuxStruct54} {C : D.AuxNs171} {σ τ : aux_sym_5908} {x x' y y' : aux_sym_3583 D.n ℝ} {u w : ℕ → aux_sym_5046 D.n ℤ} {M : ℕ}
  {γ : aux_sym_5527 D.n}

def aux_sym_3555 (j : ℕ) : aux_sym_5046 n ℤ_[p] →+* aux_sym_5046 n (ZMod (p ^ j)) := (toZModPow j).mapMatrix
def aux_sym_8374 (N : ℕ) : aux_sym_5046 n ℤ →+* aux_sym_5046 n (ZMod N) := (Int.castRingHom _).mapMatrix
def aux_decl_54 : aux_sym_5046 n ℤ →+* aux_sym_5046 n ℤ_[p] := (Int.castRingHom _).mapMatrix
lemma aux_eq_lem_4113 (A : aux_sym_5046 n ℤ) : aux_sym_3555 j (aux_decl_54 (p := p) A) = aux_sym_8374 _ A := Matrix.ext fun _ _ => map_intCast (toZModPow j) _
lemma aux_iff_lem_1690 {a b : aux_sym_5046 n ℤ_[p]} : (∀ k k', (p : ℤ_[p]) ^ j ∣ a k k' - b k k') ↔ aux_sym_3555 j a = aux_sym_3555 j b := by
  simp only [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact Matrix.ext_iff
lemma aux_eq_lem_15306 {a b : aux_sym_5046 n ℤ_[p]} (h : ∀ j, aux_sym_3555 j a = aux_sym_3555 j b) : a = b := Matrix.ext fun k k' =>
  ext_of_toZModPow.1 fun j => congrFun (congrFun (h j) k) k'
lemma aux_eq_lem_4025 {i : ℕ} {a b : aux_sym_5046 n ℤ_[p]} (l : i ≤ j) (h : aux_sym_3555 j a = aux_sym_3555 j b) : aux_sym_3555 i a = aux_sym_3555 i b :=
  aux_iff_lem_1690.1 fun k k' => (pow_dvd_pow _ l).trans (aux_iff_lem_1690.2 h k k')
lemma norm_iff_lem_12 {a b : aux_sym_5046 n ℤ_[p]} : aux_sym_3555 j a = aux_sym_3555 j b ↔ ∀ k k', ‖(a - b) k k'‖ ≤ (p : ℝ) ^ (-j : ℤ) := by
  simp only [← aux_iff_lem_1690, norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton, Matrix.sub_apply]
lemma norm_lt_lem_35 {ε : ℝ} (e : 0 < ε) : ∃ j, ∀ a b : aux_sym_5046 n ℤ_[p], aux_sym_3555 j a = aux_sym_3555 j b → ∀ k k', ‖(a - b) k k'‖ < ε :=
  (exists_pow_neg_lt p e).imp fun _ l _ _ h k k' => (norm_iff_lem_12.1 h k k').trans_lt l
lemma aux_decl_188 : 0 < p ^ j := pow_pos hp.out.pos j
lemma aux_sym_4182 : 0 < 3 * p ^ j := Nat.mul_pos three_pos aux_decl_188
variable {a b : aux_sym_5046 D.n ℤ_[p]}
lemma mk_iff : aux_sym_7954 C σ y y' a ↔ ∃ w, C.AuxNs1714 σ y y' w ∧ ∀ j, aux_sym_3555 j a = aux_sym_8374 _ (w (p ^ j)) :=
  exists_congr fun w => and_congr_right fun _ => forall_congr' fun j => (aux_iff_lem_1690 (b := aux_decl_54 (w (p ^ j)))).trans (by rw [aux_eq_lem_4113])
omit hp in
lemma aux_sym_6375 (m : C.AuxNs1714 σ y y' u) {N : ℕ} (M0 : 0 < M) (d : N ∣ M) : aux_sym_2711 N (u N) (u M) := (C.wf _ _ _ _ m).2.2.2.1 N M M0 d
omit hp in
lemma aux_lem_361 (m : C.AuxNs1714 σ y y' u) (m' : C.AuxNs1714 σ y y' w) {N : ℕ} (aux_sym_3759 : 0 < N) : aux_sym_2711 N (w N) (u N) := by
  obtain ⟨β, b, e, c⟩ := (auxDef_13783 C).aux_sym_192 m (one_mem _) ((aux_sym_10665.P.aux_sym_324 y).symm ▸ m' :)
  obtain rfl : β = 1 := congrArg Subtype.val (aux_sym_10665.P.aux_decl_202 L.aux_lem_8125 dvd_rfl (C.wf _ _ _ _ m).2.1 ⟨β, b⟩ e.symm)
  simpa using c N aux_sym_3759
lemma aux_eq_lem_16374 (m : C.AuxNs1714 σ y y' w) : ∃ a : aux_sym_5046 D.n ℤ_[p], ∀ j, aux_sym_3555 j a = aux_sym_8374 _ (w (p ^ j)) := by
  have h : ∀ k k' i, (p : ℤ) ^ i ∣ w (p ^ (i + 1)) k k' - w (p ^ i) k k' := fun k k' i => by
    exact_mod_cast aux_lem_4726 (aux_sym_6375 m aux_decl_188 (pow_dvd_pow p i.le_succ)) k k'
  exact ⟨fun k k' => ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ p (h k k')), fun j => Matrix.ext fun k k' =>
    toZModPow_ofIntSeq_of_pow_dvd_sub _ p (h k k') j⟩
lemma aux_lem_22748 (h : aux_sym_7954 C σ y y' a) (m : C.AuxNs1714 σ y y' u) (M0 : 0 < M) (d : p ^ j ∣ M) {A : aux_sym_5046 D.n ℤ} (c : aux_sym_2711 M (u M) A) :
    aux_sym_3555 j a = aux_sym_8374 _ A := by
  obtain ⟨w, m', e⟩ := mk_iff.1 h
  exact (e j).trans (aux_lem_1067.1 (aux_lem_30736 (aux_lem_361 m m' aux_decl_188) (aux_lem_30736 (aux_sym_6375 m M0 d) (aux_sym_9260 d c))))
lemma aux_eq_lem_15964 (h : aux_sym_7954 C σ y y' a) (h' : aux_sym_7954 C σ y y' b) : a = b := h.elim fun _ m => aux_eq_lem_15306 fun _ =>
  (aux_lem_22748 h m.1 aux_decl_188 dvd_rfl aux_sym_6933).trans (aux_lem_22748 h' m.1 aux_decl_188 dvd_rfl aux_sym_6933).symm
lemma aux_lem_581 (h : aux_sym_7954 C σ x y a) (h' : aux_sym_7954 C τ y y' b) : aux_sym_7954 C (τ * σ) x y' (b * a) := by
  obtain ⟨w, m, e⟩ := mk_iff.1 h
  obtain ⟨w', m', e'⟩ := mk_iff.1 h'
  exact mk_iff.2 ⟨_, C.mul _ _ _ _ _ _ _ m m', fun j => by rw [map_mul, map_mul, e, e']⟩
lemma mk_one (m : y ∈ D.X) (g : γ ∈ D.aux_sym_5807 3) : aux_sym_7954 C 1 y (aux_sym_47 γ y) (aux_decl_54 (p := p) γ.1) :=
  mk_iff.2 ⟨_, (auxDef_13783 C).one' m g, fun _ => aux_eq_lem_4113 _⟩
lemma aux_lem_4047 (h : aux_sym_7954 C σ y y' a) : ∃ b, aux_sym_7954 C σ⁻¹ y' y b ∧ b * a = 1 := by
  obtain ⟨w, m, e⟩ := mk_iff.1 h
  obtain ⟨w', m', c⟩ := C.inv _ _ _ _ m
  obtain ⟨b, e'⟩ := aux_eq_lem_16374 (p := p) m'
  exact ⟨b, mk_iff.2 ⟨_, m', e'⟩, aux_eq_lem_15306 fun j => by
    rw [map_mul, e, e', ← map_mul, map_one, ← map_one (aux_sym_8374 (p ^ j))]; exact aux_lem_1067.1 (c _ aux_decl_188)⟩
lemma aux_mem_lem_710 (h : aux_sym_7954 C σ y y' a) : y ∈ D.X ∧ y' ∈ D.X := h.elim fun _ m => ⟨(C.wf _ _ _ _ m.1).1, (C.wf _ _ _ _ m.1).2.1⟩
lemma aux_eq_lem_1004 (g : γ ∈ D.aux_sym_5807 3) (h : aux_sym_7954 C σ y y a) (h' : aux_sym_7954 C σ (aux_sym_47 γ y) (aux_sym_47 γ y) b) : b * aux_decl_54 γ.1 = aux_decl_54 γ.1 * a :=
  aux_eq_lem_15964 (σ := σ) (aux_lem_581 (mk_one (aux_mem_lem_710 h).1 g) h' :) (aux_lem_581 h (mk_one (aux_mem_lem_710 h).1 g) :)
lemma aux_lem_27912 (g : γ ∈ D.aux_sym_5807 3) (h : aux_sym_7954 C σ y y a) : aux_sym_7954 C σ (aux_sym_47 γ y) (aux_sym_47 γ y) (aux_decl_54 γ.1 * (a * aux_decl_54 γ⁻¹.1)) := by
  have := mk_one (C := C) (p := p) (aux_sym_3705 g (aux_mem_lem_710 h).1) (inv_mem g)
  rw [aux_sym_3653] at this
  exact (aux_lem_581 (aux_lem_581 this h) (mk_one (aux_mem_lem_710 h).1 g) :)
omit hp in
lemma aux_eq_lem_10227 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (x : aux_sym_3583 D.n R) :
    f.mapMatrix (ad D.L R x) = ad D.L R' (f ∘ x) := by
  ext i k; simp [ad, Matrix.sum_apply]
omit hp in
lemma aux_eq_lem_2050 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : aux_sym_5046 n R) (x : aux_sym_3583 n R) :
    f ∘ (g *ᵥ x) = f.mapMatrix g *ᵥ (f ∘ x) := funext fun i => RingHom.map_mulVec f g x i
lemma aux_lem_3959 (h : aux_sym_7954 C σ y y' a) : Lie.AuxNs120 D.L a := by
  obtain ⟨b, -, e⟩ := aux_lem_4047 h
  obtain ⟨w, m, r⟩ := mk_iff.1 h
  refine ⟨⟨⟨a, b, mul_eq_one_comm.1 e, e⟩, rfl⟩, fun x => aux_eq_lem_15306 fun j => ?_⟩
  choose z hz using fun i => ZMod.intCast_surjective (toZModPow j (x i))
  have c : aux_sym_8374 _ _ = aux_sym_8374 _ _ := aux_lem_1067.1 ((C.wf _ _ _ _ m).2.2.2.2 _ (aux_decl_188 (p := p) (j := j)) z).1
  rw [map_mul, map_mul, aux_sym_8374, aux_eq_lem_10227, aux_eq_lem_10227, aux_eq_lem_2050, ← aux_sym_8374, ← r, show Int.castRingHom _ ∘ z = toZModPow j ∘ x from funext hz] at c
  rw [map_mul, map_mul, aux_sym_3555, aux_eq_lem_10227, aux_eq_lem_10227, aux_eq_lem_2050]
  exact c
omit hp in
lemma aux_lem_18023 (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : x ∈ D.X) {c₀} (n : C.θ M x c₀ ≠ 0)
    (h : ∀ i, σ (aux_sym_138 (C.θ M) c₀ x i) = aux_sym_138 (C.θ M) c₀ x i) : ∃ w, C.AuxNs1714 σ x x w ∧ aux_sym_2711 M (w M) 1 := by
  obtain ⟨x', u, k, c⟩ := (C.ex M σ M0 aux_sym_7414 z).1 x m
  have q := (C.ex M σ M0 aux_sym_7414 z).2 _ _ _ k c
  obtain ⟨β, g, e⟩ := ((C.base M M0 aux_sym_7414).1.sep _ q.2.1 _ m).1 (aux_sym_4935 ((of_complex_lem_913 q _).2 n) n fun i => (h i).symm.trans (eq_of_complex_lem_246 q _ i))
  have r := ((aux_lem_419 D (auxDef_13783 C) _ _ _ _ k).2.2.1 β (aux_sym_10111 aux_sym_7414 g)).1
  rw [← e] at r
  exact ⟨_, r, mul_one (1 : aux_sym_5046 D.n ℤ) ▸ aux_sym_6724 (aux_sym_8451 g) c⟩
lemma exists_of_subfield_complex_lem {F : Subfield ℂ} (r : AuxNs243 C F y) (f : ∀ z ∈ F, σ z = z) : ∃ a : aux_sym_5046 D.n ℤ_[p], aux_sym_7954 C σ y y a := by
  obtain ⟨c₁, n⟩ := Function.ne_iff.1 ((aux_sym_5404 C).model.ne y r.1)
  obtain ⟨w, m, -⟩ := aux_lem_18023 three_pos dvd_rfl (f _ r.2.1) r.1 n fun i => f _ (r.2.2 i c₁)
  exact (aux_eq_lem_16374 m).imp fun a e => mk_iff.2 ⟨w, m, e⟩

omit hp in
theorem rep (aux_sym_5807 : Z.AuxNs4880) : auxDef_380 := fun D C p _ => by
  classical
  refine ⟨fun σ y y' w m => (aux_eq_lem_16374 m).imp fun a e => ⟨mk_iff.2 ⟨w, m, e⟩, fun b h => aux_eq_lem_15964 h (mk_iff.2 ⟨w, m, e⟩)⟩,
    fun _ _ _ _ => aux_lem_3959, fun F y r => ?_⟩
  choose! ρ h using fun σ f => exists_of_subfield_complex_lem (p := p) (σ := σ) r f
  refine ⟨ρ, h, aux_eq_lem_15964 (h 1 fun _ _ => rfl) (by simpa [aux_sym_10665.P.aux_sym_324] using mk_one (C := C) (p := p) r.1 (one_mem _)),
    fun σ f τ g => aux_eq_lem_15964 (h _ fun z m => (congrArg σ (g z m)).trans (f z m)) (aux_lem_581 (h τ g) (h σ f)), fun ε e => ?_⟩
  obtain ⟨j, hj⟩ := norm_lt_lem_35 (p := p) (n := D.n) e
  have aux_sym_7414 := dvd_mul_right 3 (p ^ j)
  obtain ⟨c₀, n0⟩ := Function.ne_iff.1 ((C.base _ aux_sym_4182 aux_sym_7414).1.model.ne y r.1)
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((aux_sym_5404 C).model.ne y r.1)
  refine ⟨insert (C.ζ (3 * p ^ j)) (Finset.univ.image (aux_sym_138 (C.θ (3 * p ^ j)) c₀ y)), fun a ha => ?_, fun σ f k => hj _ _ ?_⟩
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · exact (C.base _ aux_sym_4182 aux_sym_7414).2.tower_top F
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact ((aux_sym_5807 D C _ 0 Fin.elim0 c₀ ⟨aux_sym_4182, ⟨1, aux_sym_7414, fun i => i.elim0⟩, fun i => i.elim0⟩ y r.1 n0).2 c₁ (.inl i) n1).ringHom_of_comp_eq
      (RingHom.codRestrict (Subalgebra.val _).toRingHom F fun x => Algebra.adjoin_le (S := { F.toSubring with
        algebraMap_mem' := fun r => SubfieldClass.ratCast_mem F r }) (by rintro _ ⟨i, rfl⟩; exact r.2.2 i c₁) x.2) (RingHom.id _)
      (fun x y c => Subtype.ext (congrArg Subtype.val c :)) rfl
  obtain ⟨w, m, c⟩ := aux_lem_18023 aux_sym_4182 aux_sym_7414 (k _ (Finset.mem_insert_self _ _)) r.1 n0 fun i =>
    k _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [aux_lem_22748 (h σ f) m aux_sym_4182 (dvd_mul_left _ _) c, map_one, map_one]

end aux_sym_6671.AuxNs2111.M
