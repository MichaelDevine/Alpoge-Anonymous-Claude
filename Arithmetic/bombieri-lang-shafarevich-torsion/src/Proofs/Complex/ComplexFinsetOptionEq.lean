import Proofs.Complex.ComplexComputable3

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4970.AuxNs6503
open aux_sym_4970.AuxStruct245 aux_sym_4970.AuxStruct245.aux_decl_845
variable {Γ : AuxStruct232} {ι κ : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)] {P : Γ.α → Prop} {F G H : Γ.α → ℂ} {n : Γ.α → ℕ}
theorem aux_decl_362 (Γ : AuxStruct232) (z : (U Γ).α) : (U Γ).arr z 1 = z.2 () := (eq_of_complex_lem_369 (Γ.arr z.1) (Function.extend cd z.2 0) 0).trans (aux_sym_8114 z.2)
theorem aux_decl_396 (Γ : AuxStruct232) (z : (U Γ).α) : (U Γ).arr z 3 = 0 := (eq_of_complex_lem_369 (Γ.arr z.1) (Function.extend cd z.2 0) 1).trans (aux_sym_8751 z.2)
theorem aux_decl_67 (Γ : AuxStruct232) (z : (U Γ).α) (n : ℕ) : (U Γ).arr z (2 * n) = Γ.arr z.1 n := eq_of_complex_lem_674 (Γ.arr z.1) (Function.extend cd z.2 0) n
theorem aux_sym_9805 (t : ℕ → ℂ) (c : ℕ) : (t ∘ fun m => if m = 1 then c else m + 1) 0 =
    (t ∘ fun m => if m = 1 then c else m + 1) 1 + (t ∘ fun m => if m = 1 then c else m + 1) 2 ↔ t 1 = t c + t 3 := by simp
namespace K
variable (k : K)
include k
theorem of_complex_lem_495 (R : ℂ → ℂ → ℂ → Prop) (hR : Γ.L.G fun _ t => R (t 0) (t 1) (t 2)) (hF : aux_sym_2464 Γ F) (hG : aux_sym_2464 Γ G) (hH : aux_sym_2464 Γ H) :
    aux_sym_4950 Γ fun a => R (F a) (G a) (H a) := by
  have h : aux_sym_4950 (U (U (U Γ))) fun z => R (z.2 ()) (z.1.2 ()) (z.1.1.2 ()) := by
    refine ⟨_, Γ.L.aux_sym_9758 _ id _ hR .id aux_sym_838, fun z => ?_⟩
    have e0 : (U (U (U Γ))).arr z 1 = z.2 () := aux_decl_362 (U (U Γ)) z
    have e1 : (U (U (U Γ))).arr z 2 = z.1.2 () := (aux_decl_67 (U (U Γ)) z 1).trans (aux_decl_362 (U Γ) z.1)
    have e2 : (U (U (U Γ))).arr z 4 = z.1.1.2 () := (aux_decl_67 (U (U Γ)) z 2).trans ((aux_decl_67 (U Γ) z.1 1).trans (aux_decl_362 Γ z.1.1))
    exact (Iff.of_eq (congr (congr (congrArg R e0.symm) e1.symm) e2.symm) :)
  exact (k.aux_sym_5283 (k.aux_sym_5283 (k.aux_sym_5283 h (k.aux_sym_8840 (k.aux_sym_8840 hF))) (k.aux_sym_8840 hG)) hH :)
theorem aux_sym_5026 (hF : aux_sym_2464 Γ F) (hG : aux_sym_2464 Γ G) (hH : aux_sym_2464 Γ H) : aux_sym_4950 Γ fun a => F a = G a + H a := (k.of_complex_lem_495 (fun x y z => x = y + z) Γ.L.add hF hG hH :)
theorem aux_sym_5985 (hF : aux_sym_2464 Γ F) (hG : aux_sym_2464 Γ G) (hH : aux_sym_2464 Γ H) : aux_sym_4950 Γ fun a => F a = G a * H a := (k.of_complex_lem_495 (fun x y z => x = y * z) Γ.L.mul hF hG hH :)
theorem add (hF : aux_sym_2464 Γ F) (hG : aux_sym_2464 Γ G) : aux_sym_2464 Γ fun a => F a + G a := (k.aux_sym_5026 (k.aux_sym_353 Γ) (k.aux_sym_8840 hF) (k.aux_sym_8840 hG) :)
theorem mul (hF : aux_sym_2464 Γ F) (hG : aux_sym_2464 Γ G) : aux_sym_2464 Γ fun a => F a * G a := (k.aux_sym_5985 (k.aux_sym_353 Γ) (k.aux_sym_8840 hF) (k.aux_sym_8840 hG) :)
theorem aux_sym_3635 (hF : aux_sym_2464 Γ F) (hG : aux_sym_2464 Γ G) : aux_sym_2464 Γ fun a => F a - G a :=
  aux_decl_314 (k.aux_sym_5026 (k.aux_sym_8840 hF) (k.aux_sym_353 Γ) (k.aux_sym_8840 hG)) fun _ => eq_sub_iff_add_eq.trans eq_comm
theorem aux_sym_256 (Γ : AuxStruct232) : aux_sym_2464 Γ fun _ => 0 := aux_decl_314 (k.aux_sym_5026 (k.aux_sym_353 Γ) (k.aux_sym_353 Γ) (k.aux_sym_353 Γ)) fun _ => left_eq_add.symm
theorem aux_sym_62 (Γ : AuxStruct232) : aux_sym_2464 Γ fun _ => 1 :=
  aux_decl_314 (k.aux_decl_400 (k.aux_sym_5985 (k.aux_sym_353 Γ) (k.aux_sym_353 Γ) (k.aux_sym_353 Γ)) (k.aux_decl_246 (k.aux_sym_5026 (k.aux_sym_353 Γ) (k.aux_sym_353 Γ) (k.aux_sym_353 Γ)))) fun _ => iff_of_complex_lem_107 _
theorem aux_sym_8622 [DecidablePred P] (h : aux_sym_4950 Γ P) (hF : aux_sym_2464 Γ F) (hG : aux_sym_2464 Γ G) : aux_sym_2464 Γ fun a => if P a then F a else G a :=
  aux_decl_314 (k.aux_sym_8755 (k.aux_sym_6762 (k.aux_sym_255 Γ) h) (k.eq (k.aux_sym_353 Γ) (k.aux_sym_8840 hF)) (k.eq (k.aux_sym_353 Γ) (k.aux_sym_8840 hG))) fun _ => aux_lem_8135 _ _ _
theorem aux_decl_340 (hn : aux_sym_4937 Γ n) : aux_sym_2464 Γ fun a => Γ.arr a (n a) := by
  obtain ⟨g, hg, e⟩ := hn
  refine ⟨_, Γ.L.aux_sym_9758 _ id _ Γ.L.add .id (aux_decl_77 hg), fun z => ?_⟩
  have e1 : (U Γ).arr z (2 * g (Γ.enc z.1)) = Γ.arr z.1 (n z.1) := (aux_decl_67 Γ z _).trans (congrArg (Γ.arr z.1) (e z.1).symm)
  refine Iff.trans ?_ (aux_sym_9805 ((U Γ).arr z) (2 * g (Γ.enc z.1))).symm
  show z.2 () = Γ.arr z.1 (n z.1) ↔ _
  rw [aux_decl_362, e1, aux_decl_396, add_zero]

theorem of_complex_lem_347 [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι) (hn : aux_sym_4937 Γ n) (s : ∀ a, ℕ → ι a → ℂ) (ψ : ∀ a, ℕ → (ι a → ℂ) → ι a → ℂ)
    (h0 : aux_sym_2464 (Γ.aux_sym_9982 ι) fun z => s z.1 0 z.2)
    (hψ : aux_sym_2464 (((N Γ).aux_sym_5049 fun z => ι z.1).aux_sym_9982 fun z => ι z.1.1) fun w => ψ w.1.1.1 w.1.1.2 w.1.2 w.2)
    (hs : ∀ a m, s a (m + 1) = ψ a m (s a m)) : aux_sym_2464 (Γ.aux_sym_9982 ι) fun z => s z.1 (n z.1) z.2 := by
  have n1 : aux_sym_4937 Γ fun a => n a + 1 := aux_lem_15761 hn _ .succ fun _ => rfl
  have h_step_2133 := k.aux_sym_5862 (k.aux_sym_6746 n1) t
  have aux_sym_7235 := k.aux_sym_192 Γ fun a => Fin (n a + 1) × ι a
  have vA := k.aux_sym_4233 Γ fun a => Fin (n a + 1) × ι a
  have init : aux_sym_4950 (Γ.aux_sym_5049 fun a => Fin (n a + 1) × ι a) fun z => ∀ l, z.2 (0, l) = s z.1 0 l := by
    have d := k.aux_sym_4711 (Γ.aux_sym_5049 fun a => Fin (n a + 1) × ι a) fun z => ι z.1
    have e : AuxStruct54 ((Γ.aux_sym_5049 fun a => Fin (n a + 1) × ι a).aux_sym_9982 fun z => ι z.1) fun w => (0 : Fin (n w.1.1 + 1)) := aux_decl_271 _ fun _ => rfl
    exact (k.aux_lem_13968 (k.aux_decl_309 aux_sym_7235 t) (k.eq (k.aux_sym_2072 vA (k.aux_sym_4537 (Γ.aux_sym_5049 fun a => Fin (n a + 1) × ι a) fun z => ι z.1) (k.aux_sym_352 e d)) (k.aux_sym_10539 h0 aux_sym_7235)) :)
  have step : aux_sym_4950 (Γ.aux_sym_5049 fun a => Fin (n a + 1) × ι a) fun z => ∀ w : Fin (n z.1) × ι z.1,
      z.2 (w.1.succ, w.2) = ψ z.1 w.1 (fun l => z.2 (w.1.castSucc, l)) w.2 := by
    have aux_sym_8287 := k.aux_sym_4537 (Γ.aux_sym_5049 fun a => Fin (n a + 1) × ι a) fun z => Fin (n z.1) × ι z.1
    obtain ⟨d1, d2⟩ := k.aux_sym_8899 (k.aux_sym_4711 (Γ.aux_sym_5049 fun a => Fin (n a + 1) × ι a) fun z => Fin (n z.1) × ι z.1)
    have e1 := aux_lem_15761 d1 (fun w => w.2.1.succ) .succ fun w => Fin.val_succ w.2.1
    have e2 := aux_lem_15761 d1 (fun w => w.2.1.castSucc) .id fun _ => rfl
    have aux_sym_7858 := aux_lem_15761 d1 (fun w => (w.2.1 : ℕ)) .id fun _ => rfl
    have aux_sym_10237 := k.aux_sym_4537 ((Γ.aux_sym_5049 fun a => Fin (n a + 1) × ι a).aux_sym_9982 fun z => Fin (n z.1) × ι z.1) fun w => ι w.1.1
    have Y := k.aux_sym_2072 vA (k.aux_sym_9701 aux_sym_8287 aux_sym_10237)
      (k.aux_sym_352 (k.aux_decl_179 aux_sym_10237 e2) (k.aux_sym_4711 ((Γ.aux_sym_5049 fun a => Fin (n a + 1) × ι a).aux_sym_9982 fun z => Fin (n z.1) × ι z.1) fun w => ι w.1.1))
    have Z := k.aux_decl_508 (Γ := N Γ) (fun z => ι z.1) (k.aux_decl_309 (k.aux_sym_4537 Γ fun _ => ℕ) t) hψ (k.aux_decl_78 (fun _ => ℕ) (k.aux_sym_9701 aux_sym_7235 aux_sym_8287) aux_sym_7858) Y d2
    exact (k.aux_lem_13968 (k.aux_decl_309 aux_sym_7235 (k.aux_sym_5862 (k.aux_sym_6746 hn) t)) (k.eq (k.aux_sym_2072 vA aux_sym_8287 (k.aux_sym_352 e1 d2)) Z) :)
  have m0 := k.aux_sym_5312 (k.aux_sym_4537 Γ ι) fun _ => Unit
  have m1 := k.aux_sym_2765 (fun a => Fin (n a + 1) × ι a) m0
  have aux_sym_1112 := k.aux_sym_192 (U (Γ.aux_sym_9982 ι)) fun z => Fin (n z.1.1 + 1) × ι z.1.1
  have e1 := aux_lem_15761 (k.aux_decl_179 (k.aux_sym_9701 m0 aux_sym_1112) hn) (fun z => Fin.last (n z.1.1.1)) .id fun _ => rfl
  have e2 := k.aux_decl_179 (k.aux_sym_9701 (k.aux_sym_255 (Γ.aux_sym_9982 ι)) aux_sym_1112) (k.aux_sym_4711 Γ ι)
  have A := k.aux_lem_8766 (k.aux_decl_309 m0 h_step_2133) (k.aux_lem_508 (k.aux_sym_6762 m1 (k.aux_decl_400 init step)) (k.eq (k.aux_decl_176 aux_sym_1112 (k.aux_sym_353 (Γ.aux_sym_9982 ι))) (k.aux_sym_2072 vA m1 (k.aux_sym_352 e1 e2))))
  exact aux_decl_314 A fun z => complex_iff_lem_44 (n z.1.1) (s z.1.1) (ψ z.1.1) (hs z.1.1) (z.2 ()) z.1.2
theorem aux_lem_20402 (hn : aux_sym_4937 Γ n) (s : Γ.α → ℕ → ℂ) (ψ : Γ.α → ℕ → ℂ → ℂ) (h0 : aux_sym_2464 Γ fun a => s a 0)
    (hψ : aux_sym_2464 (U (N Γ)) fun z => ψ z.1.1 z.1.2 (z.2 ())) (hs : ∀ a m, s a (m + 1) = ψ a m (s a m)) : aux_sym_2464 Γ fun a => s a (n a) :=
  (k.aux_sym_2072 (k.of_complex_lem_347 (k.aux_sym_8463 Γ) hn (fun a m _ => s a m) (fun a m y _ => ψ a m (y ())) (k.aux_decl_176 (k.aux_sym_4537 Γ fun _ => Unit) h0 :)
    (k.aux_decl_176 (k.aux_sym_4537 (U (N Γ)) fun _ => Unit) hψ :) fun a m => funext fun _ => hs a m) (k.mid Γ)
    (aux_decl_271 (Γ := Γ) (ι := fun _ => Unit) (fun _ => ()) fun _ => rfl) :)
theorem pow (hF : aux_sym_2464 Γ F) (hn : aux_sym_4937 Γ n) : aux_sym_2464 Γ fun a => F a ^ n a :=
  k.aux_lem_20402 hn (fun a m => F a ^ m) (fun a _ u => u * F a) (aux_sym_1771 (k.aux_sym_62 Γ) fun _ => pow_zero _)
    (k.mul (k.aux_sym_353 (N Γ)) (k.aux_sym_8840 (k.aux_decl_176 (k.aux_sym_4537 Γ fun _ => ℕ) hF)) :) fun _ _ => pow_succ _ _
theorem aux_sym_121 (hn : aux_sym_4937 Γ n) : aux_sym_2464 Γ fun a => (n a : ℂ) :=
  k.aux_lem_20402 hn (fun _ m => (m : ℂ)) (fun _ _ u => u + 1) (aux_sym_1771 (k.aux_sym_256 Γ) fun _ => Nat.cast_zero)
    (k.add (k.aux_sym_353 (N Γ)) (k.aux_sym_62 (U (N Γ))) :) fun _ m => Nat.cast_succ m
theorem int {z : Γ.α → ℤ} (h : AuxStruct54 Γ z) : aux_sym_2464 Γ fun a => (z a : ℂ) := by
  have a := k.num.2.1 Γ z h
  have b := k.aux_sym_8622 (k.aux_sym_3261 h (k.num.1 Γ _ _ a a).2.2.1) (k.aux_sym_121 a) (k.aux_sym_3635 (k.aux_sym_256 Γ) (k.aux_sym_121 a))
  exact aux_sym_1771 b fun a => aux_eq_lem_4263 (z a)
section
variable [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι) {x : ∀ a, ι a → ℂ} (hx : aux_sym_3583 Γ x)
include t hx
theorem ext (c : ℂ) (hc : aux_sym_2464 (U (N Γ)) fun _ => c) : aux_sym_2464 (N Γ) fun z => Function.extend cd (x z.1) (fun _ => c) z.2 := by
  have m0 := k.aux_sym_5312 (k.aux_sym_4537 Γ fun _ => ℕ) fun _ => Unit
  have m1 := k.aux_sym_4537 (U (N Γ)) fun z => ι z.1.1
  have e1 := aux_lem_15761 (k.aux_sym_4711 (U (N Γ)) fun z => ι z.1.1) (fun w => cd w.2) .id fun _ => rfl
  have e := k.aux_sym_3261 e1 (k.aux_decl_179 (k.aux_sym_9701 (k.aux_sym_255 (N Γ)) m1) (k.aux_sym_4711 Γ fun _ => ℕ))
  have A := k.aux_decl_400 (k.aux_lem_13968 (k.aux_decl_309 m0 t) (k.aux_lem_508 e (k.eq (k.aux_decl_176 m1 (k.aux_sym_353 (N Γ))) (k.aux_sym_10539 hx m0))))
    (k.aux_lem_508 (k.aux_lem_13968 (k.aux_decl_309 m0 t) (k.aux_decl_246 e)) (k.eq (k.aux_sym_353 (N Γ)) hc))
  exact aux_decl_314 A fun z => iff_of_complex_lem_29 inj (x z.1.1) c (z.2 ()) z.1.2
theorem aux_sym_39 : aux_sym_2464 Γ fun a => ∑ i, x a i := by
  obtain ⟨b, m, hb, -, h⟩ := id t
  have A := k.aux_lem_20402 (n := fun a => b (Γ.enc a)) ⟨b, hb, fun _ => rfl⟩ (fun a m => ∑ l ∈ Finset.range m, Function.extend cd (x a) (fun _ => 0) l)
    (fun a m u => u + Function.extend cd (x a) (fun _ => 0) m) (aux_sym_1771 (k.aux_sym_256 Γ) fun _ => Finset.sum_range_zero _)
    (k.add (k.aux_sym_353 (N Γ)) (k.aux_sym_8840 (k.ext t hx 0 (k.aux_sym_256 _))) :) fun _ _ => Finset.sum_range_succ _ _
  exact aux_sym_1771 A fun a => sum_ext inj (x a) (h a).1
theorem aux_decl_100 : aux_sym_2464 Γ fun a => ∏ i, x a i := by
  obtain ⟨b, m, hb, -, h⟩ := id t
  have A := k.aux_lem_20402 (n := fun a => b (Γ.enc a)) ⟨b, hb, fun _ => rfl⟩ (fun a m => ∏ l ∈ Finset.range m, Function.extend cd (x a) (fun _ => 1) l)
    (fun a m u => u * Function.extend cd (x a) (fun _ => 1) m) (aux_sym_1771 (k.aux_sym_62 Γ) fun _ => Finset.prod_range_zero _)
    (k.mul (k.aux_sym_353 (N Γ)) (k.aux_sym_8840 (k.ext t hx 1 (k.aux_sym_62 _))) :) fun _ _ => Finset.prod_range_succ _ _
  exact aux_sym_1771 A fun a => prod_ext inj (x a) (h a).1
theorem aux_decl_214 {φ : ∀ a, (ι a → ℂ) → ι a → ℂ} (hφ : aux_sym_3583 (Γ.aux_sym_5049 ι) fun z => φ z.1 z.2) (hn : aux_sym_4937 Γ n) : aux_sym_3583 Γ fun a => (φ a)^[n a] (x a) :=
  (k.of_complex_lem_347 t hn (fun a m => (φ a)^[m] (x a)) (fun a _ y => φ a y) hx (k.aux_sym_10539 hφ (k.aux_sym_2765 ι (k.aux_sym_4537 Γ fun _ => ℕ)) :)
    fun a m => Function.iterate_succ_apply' (φ a) m (x a) :)
end
theorem opt {x : ∀ a, ι a → ℂ} (hx : aux_sym_3583 Γ x) : aux_sym_3583 Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := by
  obtain ⟨R, r1, r2⟩ := aux_sym_152 (Γ := U (Γ.aux_sym_9982 ι)) (Δ := U (Γ.aux_sym_9982 fun a => Option (ι a))) rfl hx pp
  have p : aux_sym_4950 (U (Γ.aux_sym_9982 fun a => Option (ι a))) fun b => ((U (Γ.aux_sym_9982 fun a => Option (ι a))).enc b).unpair.2 = 0 :=
    k.aux_sym_297 ⟨fun k => k.unpair.2 = 0, aux_sym_874, fun _ => Iff.rfl⟩
  have A := k.aux_sym_8755 p (k.eq (k.aux_sym_353 (Γ.aux_sym_9982 fun a => Option (ι a))) (k.aux_sym_62 _)) r1
  refine aux_decl_314 A ?_
  rintro ⟨⟨a, _ | i⟩, u⟩
  · exact aux_iff_lem_30 (aux_lem_6511 (c := Γ.enc a) rfl) Iff.rfl
  · have e := aux_eq_zero_lem_584 (c := Γ.enc a) (n := cd i) rfl
    exact aux_iff_lem_46 e.1 (r2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, some i⟩, u⟩ e.2 rfl)
theorem of_complex_lem_285 {x : ∀ a, ι a → ℂ} (hx : aux_sym_3583 Γ x) {y : ∀ a, κ a → ℂ} (hy : aux_sym_3583 Γ y) : aux_sym_3583 Γ fun a => Sum.elim (x a) (y a) := by
  obtain ⟨R, r1, r2⟩ := aux_sym_152 (Γ := U (Γ.aux_sym_9982 ι)) (Δ := U (Γ.aux_sym_9982 fun a => ι a ⊕ κ a)) rfl hx aux_sym_4184
  obtain ⟨S, s1, s2⟩ := aux_sym_152 (Γ := U (Γ.aux_sym_9982 κ)) (Δ := U (Γ.aux_sym_9982 fun a => ι a ⊕ κ a)) rfl hy aux_sym_4184
  have p : aux_sym_4950 (U (Γ.aux_sym_9982 fun a => ι a ⊕ κ a)) fun b => ((U (Γ.aux_sym_9982 fun a => ι a ⊕ κ a)).enc b).unpair.2 % 2 = 0 :=
    k.aux_sym_297 ⟨fun k => k.unpair.2 % 2 = 0, aux_sym_9551, fun _ => Iff.rfl⟩
  have A := k.aux_sym_8755 p r1 s1
  refine aux_decl_314 A ?_
  rintro ⟨⟨a, i | i⟩, u⟩
  · have e := aux_eq_zero_lem_1254 (c := Γ.enc a) (n := cd i) rfl
    exact aux_iff_lem_30 e.1 (r2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, .inl i⟩, u⟩ e.2 rfl)
  · have e := aux_eq_zero_lem_1349 (c := Γ.enc a) (n := cd i) rfl
    exact aux_iff_lem_46 e.1 (s2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, .inr i⟩, u⟩ e.2 rfl)
end K

theorem aux_sym_8752 (mor : aux_sym_4970.AuxStruct245.mvpolyComplexDef_18) (aux_sym_8004 : aux_sym_4970.AuxStruct245.auxDef_1853) (aux_sym_7902 : aux_sym_4970.AuxStruct245.auxDef_7525) (num : aux_sym_4970.AuxStruct245.AuxNs1720) : aux_sym_4970.AuxStruct245.complexOptionSumDef_4 := by
  have k : K := ⟨mor, aux_sym_8004, aux_sym_7902, num⟩
  refine ⟨fun Γ F G hF hG => ⟨k.eq hF hG, k.add hF hG, k.mul hF hG, k.aux_sym_3635 hF hG, fun n hn => k.pow hF hn, fun p _ hp => k.aux_sym_8622 hp hF hG⟩,
    fun Γ z h => k.int h, fun Γ n h => k.aux_decl_340 h, ?_⟩
  intro Γ ι _ _ t x hx
  exact ⟨k.aux_sym_39 t hx, k.aux_decl_100 t hx, k.opt hx, fun κ _ y hy => k.of_complex_lem_285 hx hy, fun F hF => (k.of_complex_lem_787 t hF hx :), fun φ n hφ hn => k.aux_decl_214 t hx hφ hn⟩
end aux_sym_4970.AuxNs6503
