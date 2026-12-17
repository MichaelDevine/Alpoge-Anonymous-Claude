import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.General.AuxLemmas1568
import Proofs.Matrix.MatrixDetFinrankEqZero7

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs3972
open aux_sym_6671 aux_sym_6671.L aux_sym_6671.AuxNs6498.AuxNs6648 Matrix Submodule Set aux_sym_4729.AuxNs924
open aux_sym_6671.LT.A (aux_decl_38)
open aux_sym_4729.K.AuxNs366 (aux_sym_1298 aux_sym_4696 aux_lem_5573 aux_lem_10622)
open aux_sym_4729.K (aux_sym_10768 aux_sym_2733 aux_sym_8737 aux_lem_13881 aux_sym_5 aux_sym_4136)
variable {F G : Sc} {R n m : ℕ} {U V : aux_sym_5898 n}

theorem aux_sym_4600 {x : aux_sym_3583 n ℚ} (h : aux_sym_8288 R x) : aux_sym_8288 R (aux_decl_38 x) := fun i => aux_sym_2284 (Rat.castHom ℂ) (h i)
theorem aux_sym_111 {q : ℚ} (h : aux_sym_1701 R q) : ∃ a : ℤ, R.factorial * q = a ∧ |a| ≤ (R.factorial * R : ℕ) :=
  aux_le_lem_2091 ((aux_sym_1298 R q (aux_sym_2284 (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl)
theorem toc (h : aux_sym_5784 R U) : aux_sym_13 U ≤ span ℂ {x ∈ aux_sym_13 U | aux_sym_8288 R x} :=
  (complex_le_lem_54 h).trans (span_mono (by rintro _ ⟨x, p, rfl⟩; exact ⟨aux_sym_8779.2 p.1, aux_sym_4600 p.2⟩))
theorem aux_lem_18884 (h : aux_sym_5784 R U) : aux_sym_2902.AuxNs4273 U (R.factorial * R) := aux_lem_29605 h R.factorial_pos fun _ p i => aux_sym_111 (p i)
section
variable (g : AuxStruct114 F) (b : aux_sym_6058 R)
include g b
theorem aux_decl_182 : R.factorial ≤ F R := (aux_sym_5 (aux_sym_10768 b) _ 9).trans (g.le R)
theorem aux_decl_330 : R.factorial * R ≤ F R := (aux_sym_5 (aux_sym_10768 b) _ 9).trans (g.le R)
theorem aux_sym_2616 : R * (R.factorial * R) ≤ F R := (aux_sym_5 (aux_sym_10768 b) _ 9).trans (g.le R)
variable (l : n ≤ R)
include l
theorem of_complex_lem_84 {T : Set (aux_sym_3583 n ℂ)} (t : ∀ l ∈ T, aux_sym_8288 R l) (h : ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ aux_decl_38 x = 0) : aux_sym_5784 (F R) U := by
  refine (aux_sym_7711 fun x p i => (aux_lem_5573 (Fin n) R T b ((Fintype.card_fin n).trans_le l) fun l p => aux_sym_1496.2 (t l p)).1 x ((h x).1 p) i).trans
    (span_mono fun x p => ⟨(h x).2 p.1, fun i => aux_sym_8505 ?_ (aux_sym_5572 g R (k := 1))⟩)
  obtain ⟨u, v⟩ := p.2 i
  rw [← Rat.coe_int_num_of_den_eq_one u] at v ⊢
  exact aux_lem_17504 (by exact_mod_cast v) ((aux_sym_6691 b).trans (aux_le_lem_2368 1 R))
theorem aux_lem_9879 {T : Set (aux_sym_3583 n ℚ)} (t : ∀ l ∈ T, aux_sym_8288 R l) (h : ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ x = 0) : aux_sym_5784 (F R) U :=
  of_complex_lem_84 g b l (T := aux_decl_38 '' T) (forall_mem_image.2 fun l p => aux_sym_4600 (t l p)) fun x => by
    simp only [h, forall_mem_image, aux_sym_8684, Rat.cast_eq_zero]
theorem aux_sym_23 (h : aux_sym_13 U ≤ span ℂ {x ∈ aux_sym_13 U | aux_sym_8288 R x}) : ∃ T : Set (aux_sym_3583 n ℂ), (∀ l ∈ T, aux_sym_8288 (F R) l) ∧ ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ aux_decl_38 x = 0 := by
  have := ((aux_sym_378 g.le R (Fin n) {x ∈ aux_sym_13 U | aux_sym_8288 R x} (of fun x => x.1) 0 ⊤ b ((Fintype.card_fin n).trans_le l) (fun x => x.2.2)
    fun _ => aux_sym_738 (aux_sym_6691 b)).1 fun _ => ⟨trivial, fun _ => trivial⟩).1
  refine ⟨_, ?_, aux_decl_558 (fun _ => And.left) h ?_ fun l p => this l (funext fun s => p s.1 s.2)⟩
  exacts [fun _ p => p.2.1, fun l p s q => congrFun p.1 ⟨s, q⟩]
theorem of_complex_lem_431 (h : aux_sym_13 U ≤ span ℂ {x ∈ aux_sym_13 U | aux_sym_8288 R x}) : aux_sym_5784 (F (F R)) U :=
  let ⟨_, t, k⟩ := aux_sym_23 g b l h; of_complex_lem_84 g (aux_sym_8675 g b) (l.trans (aux_sym_4613 g R)) t k
theorem aux_decl_208 (h : aux_sym_5784 R U) (h' : aux_sym_5784 R V) : aux_sym_5784 (F (F R)) (U ⊓ V) :=
  let ⟨T, t, k⟩ := aux_sym_23 g b l (toc h); let ⟨T', t', k'⟩ := aux_sym_23 g b l (toc h')
  of_complex_lem_84 g (aux_sym_8675 g b) (l.trans (aux_sym_4613 g R)) (T := T ∪ T') (fun l p => p.elim (t l) (t' l)) fun x => by rw [mem_inf, k, k', forall_mem_union]
variable {C : Fin n → Matrix (Fin n) (Fin n) ℂ} (c : ∀ i, aux_sym_10453 R (C i))
include c
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem aux_sym_10326 {a} (h : {a | a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a}.Countable)
    (p : a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a) : aux_sym_10453 (F^[5] R) a := by
  have := aux_sym_4729.K.aux_sym_1728.aux_sym_10768 aux_lem_10622 b
  have : aux_sym_2733 (aux_sym_10768 b) n 0 := ⟨l⟩
  have : aux_sym_8737 ℂ (aux_sym_10768 b) C 0 := ⟨fun y => c y.1 y.2.1 y.2.2.1⟩
  have d : aux_sym_7604 (A 40 R) fun a : Matrix (Fin n) (Fin n) ℂ => a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a := aux_lem_13881 (aux_sym_10768 b) 40
  exact fun i j => aux_sym_8505 (AuxNs187.aux_sym_4293 (b.trans (aux_le_lem_2368 40 R)) (aux_sym_5 (aux_sym_10768 b) _ 40) d h p (i, j, ())) ((aux_eq_lem_6854 3 40 R).le.trans (aux_sym_4136 g (by omega) R))
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem aux_sym_7297 (l' : m ≤ R) {u : Fin m → Fin n → ℂ} (k : ∀ i, aux_sym_8288 R (u i)) {x}
    (h : {x : Fin n → ℂ | (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i}.Countable)
    (p : (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i) : aux_sym_8288 (F^[5] R) x := by
  have := aux_sym_4729.K.aux_sym_1728.aux_sym_10768 aux_lem_10622 b
  have : aux_sym_2733 (aux_sym_10768 b) n 0 := ⟨l⟩
  have : aux_sym_2733 (aux_sym_10768 b) m 0 := ⟨l'⟩
  have : aux_sym_8737 ℂ (aux_sym_10768 b) C 0 := ⟨fun y => c y.1 y.2.1 y.2.2.1⟩
  have : aux_sym_8737 ℂ (aux_sym_10768 b) u 0 := ⟨fun y => k y.1 y.2.1⟩
  have d : aux_sym_7604 (A 40 R) fun x : Fin n → ℂ => (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i := aux_lem_13881 (aux_sym_10768 b) 40
  exact fun i => aux_sym_8505 (AuxNs187.aux_sym_4293 (b.trans (aux_le_lem_2368 40 R)) (aux_sym_5 (aux_sym_10768 b) _ 40) d h p (i, ())) ((aux_eq_lem_6854 3 40 R).le.trans (aux_sym_4136 g (by omega) R))
end
section
variable {D : AuxStruct54} {U : aux_sym_5898 D.n} (g : AuxStruct114 F) (s : aux_sym_9112 R D.L)
include s
theorem aux_lem_4087 {K : Type} [CommRing K] (i) : aux_sym_10453 R ((D.L.c i).map (Int.cast : ℤ → K)) := fun j k => aux_lem_17504 (s.2.2 i j k) (aux_sym_6691 s.1)
include g
theorem aux_lem_4616 {K : Type} [CommRing K] : aux_sym_10453 (F (F R)) (aux_sym_9261 D.L K) := fun i j => aux_sym_2284 (Int.castRingHom K)
  (sum_mem_of_finset_lem_30 g (aux_sym_8675 g s.1) (((Finset.card_fin _).trans_le s.2.1).trans (aux_sym_4613 g R)) fun k _ =>
    aux_lem_2140 g s.1 ((Fintype.card_fin _).trans_le s.2.1) (aux_lem_4087 (K := ℤ) s i) (aux_lem_4087 s j) k k)
theorem aux_decl_323 (h : ∀ x, ∀ z ∈ U, ad D.L ℚ x *ᵥ z ∈ U) : aux_sym_5784 (F^[7] R) U := by
  obtain ⟨a, p, q, r⟩ := aux_sym_407 h
  have := aux_sym_10326 g s.1 s.2.1 (aux_lem_4087 s) (complex_lem_131 D) p
  exact of_complex_lem_431 g (aux_sym_3013 g s.1 5) (s.2.1.trans (up g R 0 5)) (r.trans (span_mono (forall_mem_range.2 fun j => ⟨q j, (this · j)⟩)))
theorem aux_lem_21361 {y} (h : D.aux_sym_3590 y) (k : aux_sym_8288 R y) : aux_sym_5784 (F (F R)) (D.aux_decl_364 y) := by
  obtain ⟨W, p, q⟩ := aux_iff_lem_1721 h
  have w : aux_sym_5784 (F R) W := of_complex_lem_84 g s.1 s.2.1 (T := {aux_sym_135 y}) (forall_eq.2 fun i => aux_sym_2284 Complex.ofRealHom (k i)) fun l => (p l).trans (by simp)
  exact aux_lem_9879 g (aux_sym_8675 g s.1) (s.2.1.trans (aux_sym_4613 g R)) (T := {x ∈ W | aux_sym_8288 (F R) x}) (fun _ => And.right) fun x =>
    (q x).trans ⟨fun a l c => a l c.1, fun a l c => aux_sym_8686 a (w c)⟩
variable (h : aux_sym_5784 R U)
include h
theorem of_complex_lem_510 (c : U ≤ D.aux_sym_5619 U) {x} (p : x ∈ aux_sym_13 U) (q : ad D.L ℂ x ^ 3 = -ad D.L ℂ x) : aux_sym_8288 (F^[5] R) x := by
  obtain ⟨m, l, u, k, e⟩ := complex_sum_iff_of_submodule_lem (toc h)
  exact aux_sym_7297 g s.1 s.2.1 (aux_lem_4087 s) (l.trans s.2.1) k ((aux_sym_2755 c).mono fun x a => And.intro ((e x).1 a.1) a.2) (And.intro ((e x).2 p) q)
theorem aux_lem_29678 : aux_sym_5784 (F (F R)) (D.aux_sym_5619 U) :=
  aux_lem_9879 g (aux_sym_8675 g s.1) (s.2.1.trans (aux_sym_4613 g R)) (by rintro _ ⟨x, p, i, rfl⟩; exact aux_sym_8405 g s p.2 i) (aux_sym_9375 (fun _ => And.left) h)
theorem aux_lem_25039 : aux_sym_5784 (F (F R)) (D.aux_sym_1508 U) := aux_sym_10098 h fun x p z q => subset_span ⟨subset_span ⟨x, p.1, z, q.1, rfl⟩, aux_lem_1749 g s p.2 q.2⟩
theorem aux_lem_17248 {N} (d : D.AuxNs313 U N) : D.AuxNs313 U (F^[4] R).factorial := (aux_iff_lem_1642 (Nat.factorial_pos _)).2 fun i => by
  obtain ⟨T, t, k⟩ := aux_sym_23 g s.1 s.2.1 (toc h)
  obtain ⟨z, p, -⟩ := (aux_iff_lem_1642 d.1).1 d i
  have e := aux_sym_376 k (fun _ => And.left) h i
  have c := (Fintype.card_fin _).trans_le s.2.1
  have v : ∀ x : {x ∈ U | aux_sym_8288 R x}, aux_sym_8288 (F^[3] R) (aux_decl_38 (aux_sym_9261 D.L ℚ *ᵥ x)) := fun x =>
    aux_sym_4600 (of_matrix_card_lem_8 g (aux_sym_3013 g s.1 2) (c.trans (up g R 0 2)) (aux_lem_4616 g s) (x.2.2.mono (up g R 0 2)))
  obtain ⟨w, a, o⟩ := (aux_sym_378 g.le (F^[3] R) _ _ _ _ ⊤ (aux_sym_3013 g s.1 3) (c.trans (up g R 0 3)) (by
    rintro (l | x); exacts [(t l l.2).mono (up g R 1 3), v x]) (by rintro (l | x); exacts [aux_sym_738 (aux_sym_6691 (aux_sym_3013 g s.1 3)), v x i])).2 z ((e z).2 p)
  exact ⟨w, (e w).1 a, fun j => (aux_sym_111 (o j)).imp fun _ => And.left⟩
end
variable (h : aux_sym_10637 F G)
include h
theorem aux_sym_9323 : aux_sym_8373 G := fun D R U V s => have g := h.1
  ⟨fun a => (of_complex_lem_431 g s.1 s.2.1 a).mono (h.aux_sym_333 R 2), fun a => (aux_decl_323 g s a).mono (h.aux_sym_333 R 7), fun _ a b => (aux_lem_21361 g s a b).mono (h.aux_sym_333 R 2), fun a =>
    ⟨fun b => (aux_decl_208 g s.1 s.2.1 a b).mono (h.aux_sym_333 R 2), (aux_lem_29678 g s a).mono (h.aux_sym_333 R 2), (aux_lem_25039 g s a).mono (h.aux_sym_333 R 2),
      fun _ d => ⟨_, (aux_decl_182 g (aux_sym_3013 g s.1 4)).trans (h.aux_sym_333 R 5), aux_lem_17248 g s a d⟩, fun _ p c i => aux_sym_8505 (aux_sym_7484 Complex.ofRealHom Complex.ofReal_injective
        (of_complex_lem_510 g s a c (aux_sym_6671.LT.A.aux_lem_1289.2 p.2.2) (aux_sym_8728 p.1) i)) (h.aux_sym_333 R 5), let ⟨m, φ, r, b, e⟩ := aux_decl_279 (aux_lem_18884 a)
      ⟨m, φ, r, fun i j => aux_lem_17504 (K := ℤ) ((b i j).trans (Int.ofNat_le.2 (((Nat.mul_le_mul_right _ s.2.1).trans (aux_sym_2616 g s.1)).trans (h.aux_sym_333 R 1))))
        ((aux_sym_6691 s.1).trans (h.aux_sym_333 R 0)), e⟩⟩⟩
theorem aux_sym_10852 : complexDef_167 G := fun _ R _ s a c _ p q => (of_complex_lem_510 h.1 s a c p q).mono (h.aux_sym_333 R 5)
theorem aux_sym_4680 : auxDef_12405 G := fun R _ _ b _ => ⟨fun a => (aux_lem_18884 a).trans (span_mono fun _ ⟨p, z, e, k⟩ => ⟨p, z, e, fun i =>
    (k i).trans (Int.ofNat_le.2 ((aux_decl_330 h.1 b).trans (h.aux_sym_333 R 1)))⟩),
  fun a => le_trans a (span_mono (by rintro _ ⟨p, z, rfl, k⟩; exact ⟨p, fun i => aux_lem_17504 (k i) (aux_sym_6691 b)⟩))⟩
theorem aux_decl_33 : auxDef_3558 G := fun R σ _ S b c s => by
  have g := h.1
  obtain ⟨f, k, -⟩ := aux_sym_4696 R {z | aux_sym_1701 R z} b fun _ => id
  obtain ⟨m, l, u, p, i, q⟩ := aux_sym_425 f s
  have : aux_sym_2733 (aux_sym_10768 b) {z : ℂ | aux_sym_1701 R z}.ncard 1 := ⟨k⟩
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card σ) 0 := ⟨c⟩
  replace l : m ≤ F R := l.trans ((aux_sym_5 (aux_sym_10768 b) _ 9).trans (g.le R))
  obtain ⟨t, a, j, e⟩ := aux_lem_26476 (S := S) i (fun k => subset_span (p k)) (F (F R)).factorial_pos fun x o => by
    obtain ⟨z, r⟩ := q x o
    obtain ⟨w, r', v⟩ := (aux_sym_378 g.le (F R) (Fin m) σ (of u)ᵀ x ⊤ (aux_sym_8675 g b) ((Fintype.card_fin m).trans_le l)
      (fun i k => aux_sym_8505 (s _ (p k) i) (aux_sym_4613 g R)) ((s x o).mono (aux_sym_4613 g R))).2 z ((aux_sym_192 u z).trans r)
    exact ⟨w, (aux_sym_192 u w).symm.trans r', fun k => (aux_sym_111 (v k)).imp fun _ => And.left⟩
  obtain ⟨β, w⟩ := aux_eq_lem_8575 j e
  have d : ((F (F R)).factorial : ℤ) ≤ (F^[3] R : ℕ) := Int.ofNat_le.2 (aux_decl_182 g (aux_sym_3013 g b 2))
  refine ⟨m, l.trans (h.aux_sym_333 R 1), β, fun j => ?_⟩
  have aux_sym_5404 := aux_sym_3013 g b 3
  have v := fun k => aux_lem_2683 g aux_sym_5404 (aux_lem_17504 (K := ℚ) ((a j k).trans d) (aux_sym_6691 aux_sym_5404))
    (aux_lem_4805 (aux_lem_17504 (K := ℚ) (c := ((F (F R)).factorial : ℕ)) ((Nat.abs_cast _).trans_le d) (aux_sym_6691 aux_sym_5404)))
  simp only [Int.cast_natCast] at v
  have z := of_matrix_card_lem_8 g (aux_sym_8675 g aux_sym_5404) (M := (of u)ᵀ) (((Fintype.card_fin m).trans_le l).trans (up g R 1 4))
    (fun i k => aux_sym_8505 (s _ (p k) i) (up g R 0 4)) (aux_sym_4600 v)
  rw [w, ← aux_sym_192]
  exact z.mono (h.aux_sym_333 R 5)

end aux_sym_4729.aux_sym_5021.AuxNs3972
